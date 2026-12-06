/*
 * 64-bit loads and stores on a Lean `ByteArray`, and the two aborts.
 *
 * Both functions follow the rules in DESIGN.md:
 *
 *  - bytes are copied with `memcpy` and the word is assembled with shifts on `uint64_t`, so there
 *    is no pointer cast, no aliasing, no signed arithmetic, and no dependence on the machine's
 *    byte order;
 *  - the store takes ownership and exclusivity exactly as `lean_float_array_uset` in `lean.h`
 *    does, through `lean_sarray_ensure_exclusive`;
 *  - the bounds are checked once, and an out-of-range offset behaves as the Lean definition of
 *    `readN` and `writeN` says: a load reads the bytes that are in range and `0` past the end, and
 *    a store that does not fit entirely leaves the array alone.
 *
 * `c/verify/` holds a CBMC harness for each function, which checks these against the Lean
 * definition for every input.
 */

#include <lean/lean.h>
#include <string.h>
#include <stdint.h>

/* The eight bytes at `o`, little-endian, reading `0` past the end: what the Lean definition of
 * `readN` says. The bounds are compared through the distance to the end, never as `o + 8`, so no
 * addition of an offset can overflow. */
static inline uint64_t read64_at(const uint8_t *p, size_t size, uint64_t o) {
    uint8_t b[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    if (o <= (uint64_t)size && (uint64_t)size - o >= 8) {
        memcpy(b, p + (size_t)o, 8);
    } else if (o < (uint64_t)size) {
        memcpy(b, p + (size_t)o, (size_t)((uint64_t)size - o));
    }
    return (uint64_t)b[0] | ((uint64_t)b[1] << 8) | ((uint64_t)b[2] << 16) |
           ((uint64_t)b[3] << 24) | ((uint64_t)b[4] << 32) | ((uint64_t)b[5] << 40) |
           ((uint64_t)b[6] << 48) | ((uint64_t)b[7] << 56);
}

/* `readN` at a byte offset. */
LEAN_EXPORT uint64_t bytestore_read64(b_lean_obj_arg a, uint64_t o) {
    return read64_at(lean_sarray_cptr(a), lean_sarray_size(a), o);
}

/* `readN b (i * 8)`, with the word index as a Lean `Nat`.
 *
 * The byte offset is computed here rather than in Lean, because `i * 8` in a machine word wraps
 * at an address of `2^61` and the conversion of a `Nat` to a word truncates at `2^64`: either
 * would make a load at a huge address land on another word of the array. Here the index is
 * compared in words before it is scaled, so no multiplication can overflow, and a word index that
 * does not even fit a `size_t` - a Lean bignum - is past the end by definition. Both answer `0`,
 * which is what `readN` says, since the array holds only words that were written. */
LEAN_EXPORT uint64_t bytestore_read64n(b_lean_obj_arg a, b_lean_obj_arg i) {
    if (!lean_is_scalar(i)) return 0;
    size_t w = lean_unbox(i);
    size_t size = lean_sarray_size(a);
    if (w > size / 8) return 0;
    return read64_at(lean_sarray_cptr(a), size, (uint64_t)(w * 8));
}

/* The Lean definition writes each byte with `set!`, which leaves an out-of-range index alone, so
 * eight bytes land exactly when all eight are in range. */
LEAN_EXPORT lean_obj_res bytestore_write64(lean_obj_arg a, uint64_t o, uint64_t v) {
    lean_obj_res r = lean_sarray_ensure_exclusive(a);
    size_t size = lean_sarray_size(r);
    if (o <= (uint64_t)size && (uint64_t)size - o >= 8) {
        uint8_t b[8];
        /* The mask is what the Lean definition does (`UInt8.ofNat (v / 2^(8t))`), and it says in
         * the code that the narrowing is meant. */
        b[0] = (uint8_t)(v & 0xFF);
        b[1] = (uint8_t)((v >> 8) & 0xFF);
        b[2] = (uint8_t)((v >> 16) & 0xFF);
        b[3] = (uint8_t)((v >> 24) & 0xFF);
        b[4] = (uint8_t)((v >> 32) & 0xFF);
        b[5] = (uint8_t)((v >> 40) & 0xFF);
        b[6] = (uint8_t)((v >> 48) & 0xFF);
        b[7] = (uint8_t)((v >> 56) & 0xFF);
        memcpy(lean_sarray_cptr(r) + (size_t)o, b, 8);
    }
    return r;
}

/* The slot limit has been reached, which means the address space is exhausted. Aborts the way
 * Lean's own runtime aborts when an array capacity cannot be represented.
 *
 * One argument: the Lean side asks for `Nonempty α`, not `Inhabited α`, and a proof is erased, so
 * the unit is all that is passed. */
LEAN_EXPORT lean_object * bytestore_panic_out_of_memory(lean_object * unit) {
    (void)unit;
    lean_internal_panic_out_of_memory();
}
