/*
 * CBMC harnesses for `c/mem.c`.
 *
 * Each harness runs the function on symbolic bytes and a symbolic offset and asserts that the
 * result is what the Lean definition in `Bytestore/Mem.lean` says: a load assembles eight bytes
 * in little-endian order, reading `0` past the end, and a store writes eight bytes when all eight
 * are in range and changes nothing otherwise.
 *
 * The harness stands in for the Lean runtime: `lean_sarray_size`, `lean_sarray_cptr` and
 * `lean_sarray_ensure_exclusive` are stubbed, the last as the identity, which is what the runtime
 * does for an array that is not shared.
 *
 *   cbmc --bounds-check --pointer-check --conversion-check --unsigned-overflow-check \
 *        --function verify_read64 c/verify/harness.c
 */

#include <stdint.h>
#include <string.h>
#include <assert.h>

#define N 24

/* The stubbed Lean object: a size and N bytes. */
typedef struct {
    size_t size;
    uint8_t data[N];
} sarray;

static size_t lean_sarray_size(sarray *a) { return a->size; }
static uint8_t *lean_sarray_cptr(sarray *a) { return a->data; }
static sarray *lean_sarray_ensure_exclusive(sarray *a) { return a; }

#include "mem_body.h"

/* The Lean definition of `readN`: byte `o + t` of the array, or `0` past the end. `o + t` is
 * written as a comparison on the distance to the end, so that the spec itself cannot overflow. */
static uint64_t spec_byte(sarray *a, uint64_t o, unsigned t) {
    uint64_t size = (uint64_t)a->size;
    if (o >= size || size - o <= (uint64_t)t) return 0;
    return (uint64_t)a->data[o + t];
}

static uint64_t spec_read(sarray *a, uint64_t o) {
    uint64_t v = 0;
    for (unsigned t = 0; t < 8; t++) v |= spec_byte(a, o, t) << (8 * t);
    return v;
}

void verify_read64(void) {
    sarray a;
    uint64_t o;
    __CPROVER_assume(a.size <= N);
    assert(bytestore_read64(&a, o) == spec_read(&a, o));
}

void verify_write64(void) {
    sarray a, before;
    uint64_t o, v;
    __CPROVER_assume(a.size <= N);
    before = a;
    sarray *r = bytestore_write64(&a, o, v);
    assert(r == &a);
    /* All eight bytes in range: the word reads back, and nothing else changed. */
    if (o <= (uint64_t)before.size && (uint64_t)before.size - o >= 8) {
        assert(bytestore_read64(r, o) == v);
        for (size_t i = 0; i < N; i++)
            if (i < o || i >= o + 8) assert(r->data[i] == before.data[i]);
    } else {
        /* A partial write changes nothing, as `set!` on an out-of-range index does. */
        for (size_t i = 0; i < N; i++) assert(r->data[i] == before.data[i]);
    }
}
