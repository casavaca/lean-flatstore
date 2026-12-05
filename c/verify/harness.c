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
