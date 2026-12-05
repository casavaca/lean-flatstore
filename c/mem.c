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

/* The Lean definition assembles eight bytes in little-endian order, reading `0` past the end. */
LEAN_EXPORT uint64_t bytestore_read64(b_lean_obj_arg a, uint64_t o) {
    size_t size = lean_sarray_size(a);
    uint8_t b[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    if (o <= (uint64_t)size && (uint64_t)size - o >= 8) {
        memcpy(b, lean_sarray_cptr(a) + (size_t)o, 8);
    } else if (o < (uint64_t)size) {
        memcpy(b, lean_sarray_cptr(a) + (size_t)o, (size_t)((uint64_t)size - o));
    }
    return (uint64_t)b[0] | ((uint64_t)b[1] << 8) | ((uint64_t)b[2] << 16) |
           ((uint64_t)b[3] << 24) | ((uint64_t)b[4] << 32) | ((uint64_t)b[5] << 40) |
           ((uint64_t)b[6] << 48) | ((uint64_t)b[7] << 56);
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
 * Lean's own runtime aborts when an array capacity cannot be represented. Takes the arguments of
 * a polymorphic Lean function with an `Inhabited` instance, like `lean_panic_fn`. */
LEAN_EXPORT lean_object * bytestore_panic_out_of_memory(lean_object * def_val, lean_object * unit) {
    (void)def_val;
    (void)unit;
    lean_internal_panic_out_of_memory();
}

/* A pointer whose `raw` does not fit in 63 bits is being written into a field. `alloc` never
 * returns one before the slot limit aborts, so only a pointer built by hand gets here, and the
 * word could not hold it. Aborts rather than store a truncated value. */
LEAN_EXPORT uint64_t bytestore_panic_pointer_range(b_lean_obj_arg raw) {
    (void)raw;
    lean_internal_panic("bytestore: a pointer written into a field does not fit in 63 bits");
}
