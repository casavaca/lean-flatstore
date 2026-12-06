/*
 * The words under a memory, and the out-of-memory abort.
 *
 * A `Words` (`Bytestore/Mem.lean`) is a Lean scalar array with 8-byte elements: word `i` is
 * element `i`, read and written as a `uint64_t`, the way `lean.h` reads a `FloatArray` as
 * `double`. The data starts 24 bytes into the object, so every word is aligned.
 *
 *  - A read compares the index against the size in words, and an index that is not a scalar - a
 *    Lean bignum - is past the end by definition. Both answer `0`. No index is scaled or
 *    converted before it is compared, so nothing can wrap.
 *  - A write takes ownership and exclusivity as `lean_float_array_uset` in `lean.h` does, through
 *    `lean_sarray_ensure_exclusive`, and grows the array with zeros to reach the index. It aborts
 *    at an index of `2^43` or more, which is `Mem.addrLimit`, and the runtime aborts if the
 *    allocation fails.
 *
 * `c/verify/` holds a CBMC harness for each function and a sanitizer test.
 */

#include <lean/lean.h>
#include <string.h>
#include <stdint.h>

/* `Mem.addrLimit`: `2^43` words, `64 TiB`. Below it, `i + 1` and `8 * (i + 1)` fit a `size_t`. */
#define BYTESTORE_ADDR_LIMIT ((uint64_t)1 << 43)

_Static_assert(sizeof(size_t) == 8, "bytestore needs a 64-bit size_t");

/* At least this many words are allocated when an array grows, so that small arrays do not
 * reallocate on every write. */
#define BYTESTORE_MIN_CAPACITY 512

static inline uint64_t *bytestore_words(lean_object *a) {
    return (uint64_t *)(void *)lean_sarray_cptr(a);
}

LEAN_EXPORT lean_obj_res bytestore_words_empty(lean_obj_arg unit) {
    (void)unit;
    return lean_alloc_sarray(sizeof(uint64_t), 0, 0);
}

LEAN_EXPORT uint64_t bytestore_words_read(b_lean_obj_arg a, b_lean_obj_arg i) {
    if (!lean_is_scalar(i)) return 0;
    size_t w = lean_unbox(i);
    if (w >= lean_sarray_size(a)) return 0;
    return bytestore_words(a)[w];
}

/* `a` grown to `n` words, the new ones zero. `a` is exclusive and has fewer than `n` words.
 *
 * Only the new words are written. When the capacity does not reach `n` the array moves to a new
 * one of at least twice the capacity, and the rest of that capacity is left untouched, so a run
 * faults in only the memory it uses. The new array is marked linear, so that a write that would
 * copy it aborts under `LEAN_ABORT_ON_NONLINEAR=1` instead of silently costing a copy. */
static lean_object *bytestore_grow(lean_object *a, size_t n) {
    size_t size = lean_sarray_size(a);
    size_t cap = lean_sarray_capacity(a);
    if (n > cap) {
        size_t c = 2 * cap;
        if (c < n) c = n;
        if (c < BYTESTORE_MIN_CAPACITY) c = BYTESTORE_MIN_CAPACITY;
        lean_object *r = lean_alloc_sarray(sizeof(uint64_t), size, c);
        memcpy(bytestore_words(r), bytestore_words(a), size * sizeof(uint64_t));
        lean_dec_ref(a);
        lean_sarray_mark_linear_core(r);
        a = r;
    }
    memset(bytestore_words(a) + size, 0, (n - size) * sizeof(uint64_t));
    lean_sarray_set_size(a, n);
    return a;
}

LEAN_EXPORT lean_obj_res bytestore_words_write(lean_obj_arg a, uint64_t i, uint64_t v) {
    if (i >= BYTESTORE_ADDR_LIMIT) lean_internal_panic_out_of_memory();
    lean_object *r = lean_sarray_ensure_exclusive(a);
    if (i >= lean_sarray_size(r)) r = bytestore_grow(r, (size_t)i + 1);
    bytestore_words(r)[i] = v;
    return r;
}

/* The address space is exhausted. Aborts the way Lean's own runtime aborts when an array capacity
 * cannot be represented.
 *
 * One argument: the Lean side asks for `Nonempty α`, not `Inhabited α`, and a proof is erased, so
 * the unit is all that is passed. */
LEAN_EXPORT lean_object * bytestore_panic_out_of_memory(lean_object * unit) {
    (void)unit;
    lean_internal_panic_out_of_memory();
}
