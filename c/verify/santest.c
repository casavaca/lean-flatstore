/* Runs the read and the write over every index around the array bounds, and across a growth past
 * the capacity, against a plain reference array, under the sanitizers. The Lean object is
 * stubbed. */
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>

#include <lean/lean.h>
#include "../mem.c"

#define N 40

static sarray *scalar(size_t w) { return (sarray *)(void *)((w << 1) | 1); }

int main(void) {
    unsigned long checks = 0;
    uint64_t vs[4] = {0, 1, 0x0123456789abcdefULL, 0xffffffffffffffffULL};
    for (size_t size = 0; size <= N; size += 5) {
        for (size_t cap = size; cap <= N; cap += 7) {
            for (uint64_t i = 0; i <= N + 9; i++) {
                for (int k = 0; k < 4; k++) {
                    sarray *a = lean_alloc_sarray(sizeof(uint64_t), size, cap);
                    uint64_t ref[N + 10] = {0};
                    for (size_t j = 0; j < size; j++)
                        ((uint64_t *)(void *)a->data)[j] = ref[j] = j * 0x9e3779b97f4a7c15ULL + k;
                    a = bytestore_words_write(a, i, vs[k]);
                    ref[i] = vs[k];
                    size_t want = i < size ? size : (size_t)i + 1;
                    assert(a->size == want && a->size <= a->capacity);
                    for (size_t j = 0; j <= N + 12; j++)
                        assert(bytestore_words_read(a, scalar(j)) == (j < want ? ref[j] : 0));
                    /* Indices too large to be a word of any array, and a bignum. */
                    assert(bytestore_words_read(a, scalar(SIZE_MAX >> 1)) == 0);
                    assert(bytestore_words_read(a, scalar((size_t)1 << 61)) == 0);
                    assert(bytestore_words_read(a, (sarray *)(void *)(uintptr_t)16) == 0);
                    lean_dec_ref(a);
                    checks++;
                }
            }
        }
    }
    printf("ok: %lu cases\n", checks);
    return 0;
}
