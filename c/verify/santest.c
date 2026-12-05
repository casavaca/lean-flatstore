/* Runs the two functions over every offset around the array bounds and checks the round trip
 * against a byte-by-byte reference, under the sanitizers. The Lean object is stubbed. */
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>

#define N 64
typedef struct { size_t size; uint8_t data[N]; } sarray;
static size_t lean_sarray_size(sarray *a) { return a->size; }
static uint8_t *lean_sarray_cptr(sarray *a) { return a->data; }
static sarray *lean_sarray_ensure_exclusive(sarray *a) { return a; }
#include "mem_body.h"

static uint64_t spec_read(sarray *a, uint64_t o) {
    uint64_t v = 0, size = a->size;
    for (unsigned t = 0; t < 8; t++)
        if (o < size && size - o > t) v |= (uint64_t)a->data[o + t] << (8 * t);
    return v;
}

int main(void) {
    unsigned long checks = 0;
    for (size_t size = 0; size <= N; size += 8) {
        for (uint64_t o = 0; o <= size + 9; o++) {
            uint64_t vs[4] = {0, 1, 0x0123456789abcdefULL, 0xffffffffffffffffULL};
            for (int i = 0; i < 4; i++) {
                sarray a;
                a.size = size;
                for (size_t j = 0; j < N; j++) a.data[j] = (uint8_t)(j * 7 + i);
                sarray before = a;
                bytestore_write64(&a, o, vs[i]);
                assert(bytestore_read64(&a, o) == spec_read(&a, o));
                if (o <= size && size - o >= 8) {
                    assert(bytestore_read64(&a, o) == vs[i]);
                    for (size_t j = 0; j < N; j++)
                        if (j < o || j >= o + 8) assert(a.data[j] == before.data[j]);
                } else {
                    assert(memcmp(a.data, before.data, N) == 0);
                }
                /* Offsets at the very top of the range. */
                sarray b = before;
                bytestore_write64(&b, UINT64_MAX - (uint64_t)i, vs[i]);
                assert(memcmp(b.data, before.data, N) == 0);
                assert(bytestore_read64(&b, UINT64_MAX - (uint64_t)i) == 0);
                checks++;
            }
        }
    }
    printf("ok: %lu cases\n", checks);
    return 0;
}
