/* Compare expand_key with the expected arrays for public synthetic
 * fixtures. No production key generation or private output. */
#include <inttypes.h>
#include <stdio.h>
#include "../reference/latticepost.c"

static int matches(uint32_t x) {
    uint32_t expected;
    return scanf("%" SCNu32, &expected) == 1 && x == expected;
}

static int check_poly(const poly *p) {
    for (unsigned j = 0; j < N; ++j)
        if (!matches(p->x[j])) return 0;
    return 1;
}

int main(void) {
    lp_signer key = {0};
    uint8_t raw[SK];
    if (fread(raw, 1, SK, stdin) != SK ||
        fread(key.pk, 1, LP_PUBLIC, stdin) != LP_PUBLIC) return 1;
    int ok = expand_key(&key, raw);
    if (!matches((uint32_t)ok)) return 2;
    if (!ok) return 0;
    if (!check_poly(&key.root)) return 3;
    for (unsigned j = 0; j < 64; ++j)
        if (!matches(key.tr[j])) return 4;
    for (unsigned r = 0; r < K; ++r)
        for (unsigned c = 0; c < L; ++c)
            if (!check_poly(&key.a[r][c])) return 5;
    for (unsigned i = 0; i < L; ++i)
        if (!check_poly(&key.s1[i])) return 6;
    for (unsigned i = 0; i < K; ++i)
        if (!check_poly(&key.s2[i])) return 7;
    for (unsigned i = 0; i < K; ++i)
        if (!check_poly(&key.t0[i])) return 8;
    char extra;
    return scanf(" %c", &extra) == EOF ? 0 : 9;
}
