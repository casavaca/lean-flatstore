/*
 * Enough of `lean/lean.h` to compile `c/mem.c` outside Lean, so that CBMC and the sanitizer test
 * check that file itself rather than a copy of it.
 *
 * A Lean scalar array is a header and the bytes; here it is a size and a fixed buffer, whose
 * length `N` the including file sets. `lean_sarray_ensure_exclusive` is the identity, which is
 * what the runtime does for an array that is not shared, and the only case these functions see:
 * the caller holds the only reference.
 */

#ifndef BYTESTORE_LEAN_STUB_H
#define BYTESTORE_LEAN_STUB_H

#include <stdint.h>
#include <stdlib.h>

#ifndef N
#define N 24
#endif

typedef struct {
    size_t size;
    uint8_t data[N];
} sarray;

typedef sarray *lean_object;
typedef sarray *b_lean_obj_arg;
typedef sarray *lean_obj_arg;
typedef sarray *lean_obj_res;

#define LEAN_EXPORT

static inline size_t lean_sarray_size(sarray *a) { return a->size; }

/* A Lean `Nat` is a tagged scalar when it is small and a pointer to a bignum otherwise. The stub
 * models that with the same tag bit the runtime uses, so that the word-index read can be checked
 * on both kinds of argument. */
static inline int lean_is_scalar(sarray *o) { return ((size_t)(void *)o & 1) == 1; }
static inline size_t lean_unbox(sarray *o) { return (size_t)(void *)o >> 1; }
static inline uint8_t *lean_sarray_cptr(sarray *a) { return a->data; }
static inline sarray *lean_sarray_ensure_exclusive(sarray *a) { return a; }
__attribute__((noreturn)) static inline void lean_internal_panic_out_of_memory(void) { abort(); }
__attribute__((noreturn)) static inline void lean_internal_panic(char const *msg) { (void)msg; abort(); }

#endif
