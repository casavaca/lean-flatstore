/*
 * CBMC harnesses for `c/mem.c`, which this file includes, so that the checks are about that file
 * and not about a copy of it. `stub/lean/lean.h` stands in for the Lean runtime.
 *
 * Each harness runs a function on a symbolic array of words and a symbolic index and asserts what
 * `MemPrim/Mem.lean` trusts it to do: a read answers the word at the index, and `0` past the end
 * or at an index that is not a scalar; a write puts the word there, grows the array with zeros to
 * reach it, and changes no other word; a write at `2^43` or more aborts.
 *
 * `c/verify/run.sh` runs these.
 */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>

#include <lean/lean.h>
#include "../mem.c"

/* The largest array the harnesses build, in words. */
#define N 4

/* No body: CBMC answers a nondeterministic value. */
uint64_t nondet_u64(void);
size_t nondet_size(void);

/* An array of `size <= N` symbolic words, with a capacity between `size` and `N`. */
static sarray *symbolic_words(void) {
    size_t size = nondet_size(), cap = nondet_size();
    __CPROVER_assume(size <= cap && cap <= N);
    sarray *a = lean_alloc_sarray(sizeof(uint64_t), size, cap);
    for (size_t j = 0; j < cap; j++) ((uint64_t *)(void *)a->data)[j] = nondet_u64();
    return a;
}

static uint64_t word(sarray *a, size_t j) { return ((uint64_t *)(void *)a->data)[j]; }

/* A scalar index: the tagged representation of `w`. */
static sarray *scalar(size_t w) { return (sarray *)(void *)((w << 1) | 1); }

void verify_read(void) {
    sarray *a = symbolic_words();
    size_t w = nondet_size();
    __CPROVER_assume(w <= SIZE_MAX >> 1);
    uint64_t got = bytestore_words_read(a, scalar(w));
    if (w < a->size) {
        assert(got == word(a, w));
    } else {
        assert(got == 0);
    }
}

/* A bignum index - anything the runtime does not tag - reads `0`: it is past the end of any
 * array, since an array holds fewer than `SIZE_MAX` words. */
void verify_read_big(void) {
    sarray *a = symbolic_words();
    size_t p = nondet_size();
    __CPROVER_assume((p & 1) == 0);
    assert(bytestore_words_read(a, (sarray *)(void *)p) == 0);
}

void verify_write(void) {
    sarray *a = symbolic_words();
    size_t size = a->size;
    uint64_t before[N];
    for (size_t j = 0; j < N; j++) before[j] = j < size ? word(a, j) : 0;
    uint64_t i = nondet_u64(), v = nondet_u64();
    /* Far enough past the end to make the array grow past its capacity. */
    __CPROVER_assume(i < 2 * N);
    sarray *r = bytestore_words_write(a, i, v);
    assert(r->size == (i < size ? size : (size_t)i + 1));
    assert(r->size <= r->capacity);
    assert(word(r, (size_t)i) == v);
    for (size_t j = 0; j < r->size; j++) {
        if (j == i) continue;
        assert(word(r, j) == (j < size ? before[j] : 0));
    }
}

/* A write at `Mem.addrLimit` or above aborts: the call does not return. */
void verify_write_limit(void) {
    sarray *a = symbolic_words();
    uint64_t i = nondet_u64(), v = nondet_u64();
    __CPROVER_assume(i >= ((uint64_t)1 << 43));
    bytestore_words_write(a, i, v);
    assert(0);
}
