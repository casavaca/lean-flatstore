/*
 * Enough of `lean/lean.h` to compile `c/mem.c` outside Lean, so that CBMC and the sanitizer test
 * check that file itself rather than a copy of it.
 *
 * A Lean scalar array is a header and its elements; here it is a size, a capacity, the linearity
 * mark and a separately allocated buffer of `capacity` elements. `lean_sarray_ensure_exclusive`
 * is the identity, which is what the runtime does for an array that is not shared, and the only
 * case these checks exercise: the caller holds the only reference.
 */

#ifndef BYTESTORE_LEAN_STUB_H
#define BYTESTORE_LEAN_STUB_H

#include <stdint.h>
#include <stdlib.h>

typedef struct {
    size_t size;
    size_t capacity;
    int linear;
    uint8_t *data;
} sarray;

typedef sarray lean_object;
typedef sarray *b_lean_obj_arg;
typedef sarray *lean_obj_arg;
typedef sarray *lean_obj_res;
typedef sarray *u_lean_obj_arg;

#define LEAN_EXPORT

__attribute__((noreturn)) static inline void lean_internal_panic_out_of_memory(void) { abort(); }

static inline sarray *lean_alloc_sarray(unsigned elem_size, size_t size, size_t capacity) {
    sarray *o = malloc(sizeof(sarray));
    if (!o) lean_internal_panic_out_of_memory();
    o->data = malloc((size_t)elem_size * capacity + 1);
    if (!o->data) lean_internal_panic_out_of_memory();
    o->size = size;
    o->capacity = capacity;
    o->linear = 0;
    return o;
}

static inline void lean_dec_ref(sarray *o) {
    free(o->data);
    free(o);
}

static inline size_t lean_sarray_size(sarray *a) { return a->size; }
static inline size_t lean_sarray_capacity(sarray *a) { return a->capacity; }
static inline void lean_sarray_set_size(sarray *a, size_t sz) { a->size = sz; }
static inline void lean_sarray_mark_linear_core(sarray *a) { a->linear = 1; }
static inline uint8_t *lean_sarray_cptr(sarray *a) { return a->data; }
static inline sarray *lean_sarray_ensure_exclusive(sarray *a) { return a; }

/* A Lean `Nat` is a tagged scalar when it is small and a pointer to a bignum otherwise. The stub
 * models that with the same tag bit the runtime uses, so that the read can be checked on both
 * kinds of argument. */
static inline int lean_is_scalar(sarray *o) { return ((size_t)(void *)o & 1) == 1; }
static inline size_t lean_unbox(sarray *o) { return (size_t)(void *)o >> 1; }

#endif
