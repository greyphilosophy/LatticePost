/* Synthetic public coefficients only. Run the unchanged attempt() and
 * compare its scratch arrays before the caller clears them. */
#include <inttypes.h>
#include <stdio.h>
#include "../reference/latticepost.c"

static int get_signed(int32_t *p, unsigned n) {
    for (unsigned j = 0; j < n; ++j)
        if (scanf("%" SCNd32, &p[j]) != 1) return 0;
    return 1;
}

static int prepare_key(poly *p, unsigned n, const poly *root) {
    for (unsigned i = 0; i < n; ++i) {
        int32_t s[N];
        if (!get_signed(s, N)) return 0;
        for (unsigned j = 0; j < N; ++j) {
            if (s[j] < -Q || s[j] >= 2*Q) return 0;
            p[i].x[j] = reduce(s[j]);
        }
        ntt(&p[i], root);
    }
    return 1;
}

static void emit(const poly *p) {
    for (unsigned j = 0; j < N; ++j) printf("%" PRIu32 " ", p->x[j]);
}

int main(void) {
    lp_signer key = {0};
    work w = {0};
    roots(&key.root);
    for (unsigned i = 0; i < 64; ++i) w.hash[i] = (uint8_t)i;
    if (!get_signed(w.lo, Z)) return 1;
    for (unsigned i = 0; i < Z; ++i) {
        uint32_t offset;
        if (w.lo[i] < -(Q-BETA) || w.lo[i] > Q ||
            scanf("%" SCNu32, &offset) != 1 || offset >= MAX_Z+2*BETA) return 1;
        for (unsigned b = 0; b < 4; ++b)
            w.trial.random[4*i+b] = (uint8_t)(offset >> (8*b));
    }
    for (unsigned i = 0; i < K; ++i)
        for (unsigned j = 0; j < L; ++j)
            for (unsigned k = 0; k < N; ++k) {
                uint32_t *x = &key.a[i][j].x[k];
                if (scanf("%" SCNu32, x) != 1 || *x >= Q) return 1;
            }
    if (!prepare_key(key.s1, L, &key.root) || !prepare_key(key.s2, K, &key.root) ||
        !prepare_key(key.t0, K, &key.root)) return 1;
    poly x = key.a[0][0], y = x, p;
    emit(&key.root);
    ntt(&x, &key.root);
    inverse(&y, &key.root);
    product(&p, &key.a[0][0], &key.a[0][1], &key.root);
    emit(&x);
    emit(&y);
    emit(&p);
    int ok = attempt(&key, MAX_Z, &w);
    if (ok != LP_OK && ok != LP_INVALID) return 2;
    for (unsigned i = 0; i < L; ++i) emit(&w.trial.y[i]);
    for (unsigned i = 0; i < K; ++i) emit(&w.trial.w[i]);
    emit(&w.trial.c);
    for (unsigned i = 0; i < Z; ++i) printf("%" PRId32 " ", w.trial.z[i]);
    for (unsigned i = 0; i < W; ++i) printf("%" PRId32 " ", w.trial.r[i]);
    for (unsigned i = 0; i < W; ++i) printf("%" PRId32 " ", w.trial.v[i]);
    printf("%d ", ok);
    for (unsigned i = SEED; i < LP_SIGNATURE; ++i) printf("%u ", (unsigned)w.trial.sig[i]);
    for (unsigned i = 64; i < sizeof w.hash; ++i) printf("%u ", (unsigned)w.hash[i]);
    for (unsigned i = 0; i < SEED; ++i) printf("%u ", (unsigned)w.trial.sig[i]);
    return ferror(stdout) || fflush(stdout) != 0;
}
