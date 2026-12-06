/*
 * CBMC harnesses for `c/mem.c`, which this file includes, so that the checks are about that file
 * and not about a copy of it. `stub/lean/lean.h` stands in for the Lean runtime.
 *
 * Each harness runs a function on symbolic bytes and a symbolic offset and asserts that the
 * result is what the Lean definition in `Bytestore/Mem.lean` says, transcribed below: `readN`
 * assembles eight bytes in little-endian order, reading `0` past the end, and `writeN` writes the
 * eight bytes when all eight are in range and leaves the array alone otherwise.
 *
 * `c/verify/run.sh` runs these.
 */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>

#define N 24
#include <lean/lean.h>
#include "../mem.c"

/* `readN`'s byte `o + t`: that byte of the array, or `0` past the end. The index is compared
 * through the distance to the end, so that the spec itself cannot overflow. */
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

/* The word-index read: `readN b (i * 8)` for a scalar index that fits, and `0` for an index that
 * is past the end or is a bignum. The spec is stated on the byte offset as a `uint64_t` product
 * that CBMC checks for overflow, so the harness itself cannot hide a wrap. */
void verify_read64n(void) {
    sarray a;
    size_t w;
    __CPROVER_assume(a.size <= N);
    /* A scalar index: the tagged representation of `w`. */
    __CPROVER_assume(w <= SIZE_MAX >> 1);
    sarray *i = (sarray *)(void *)((w << 1) | 1);
    uint64_t got = bytestore_read64n(&a, i);
    if (w > (size_t)a.size / 8) {
        assert(got == 0);
    } else {
        assert(got == spec_read(&a, (uint64_t)w * 8));
    }
}

/* A bignum index - anything the runtime does not tag - reads `0`: it is past the end of any
 * array, since an array holds at most `SIZE_MAX` bytes. */
void verify_read64n_big(void) {
    sarray a;
    size_t p;
    __CPROVER_assume(a.size <= N);
    __CPROVER_assume((p & 1) == 0);
    assert(bytestore_read64n(&a, (sarray *)(void *)p) == 0);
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
        /* `writeN` writes nothing unless all eight bytes are in range. */
        for (size_t i = 0; i < N; i++) assert(r->data[i] == before.data[i]);
    }
}
