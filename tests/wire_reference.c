/* Compare public test patterns with Lean. No keys or signing calls.
 * Include the reference here so the tests exercise its static routines. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "../reference/latticepost.c"

static void record(const char *name, unsigned id, const uint8_t *bytes, size_t n) {
    printf("%s %u ", name, id);
    for (size_t j = 0; j < n; ++j) printf("%02x", (unsigned)bytes[j]);
    puts("");
}

#if LP_ML_DSA == 44
#define MODE "44"
#define LEVEL "44"
#else
#define MODE ""
#define LEVEL "65"
#endif

static void sampling(void) {
    uint8_t words[MASK_BYTES], packet[1+3*Z], stream[CHALLENGE_BYTES];
    uint32_t out[Z];
    for (unsigned t = 0; t < 256; ++t) {
        if (!lp_bytes((uint8_t)t)) continue;
        unsigned d = (unsigned)width((uint8_t)t) + 2*BETA;
        uint64_t cut = (UINT64_C(1) << 32)/d*d;
        assert(cut < (UINT64_C(1) << 32));
        for (unsigned skips = 45; skips <= 46; ++skips) {
            for (unsigned j = 0; j < WORDS; ++j) {
                uint64_t n = j < skips ? cut : j == skips ? cut-1 : (UINT64_C(2654435761)*j)%cut;
                for (unsigned k = 0; k < 4; ++k) words[4*j+k] = (uint8_t)(n >> (8*k));
            }
            packet[0] = (uint8_t)sample(words, d, out);
            for (unsigned j = 0; j < Z; ++j)
                for (unsigned k = 0; k < 3; ++k) packet[1+3*j+k] = (uint8_t)(out[j] >> (8*k));
            record("mask" LEVEL, t, packet, packet[0] ? 1+3*Z : 1);
        }
    }
    for (unsigned n = 0; n < 4; ++n) {
        poly c;
        memset(stream, 165, 8);
        for (unsigned j = 0; j < CHALLENGE_BYTES-8; ++j)
            stream[j+8] = (uint8_t)(n == 0 ? 0 : n == 1 ? 255 :
                n == 2 ? (j < CHALLENGE_BYTES-8-TAU ? 255 : j+8) : 13*j+7);
        packet[0] = (uint8_t)challenge(stream, &c);
        for (unsigned j = 0; j < N; ++j)
            packet[1+j] = (uint8_t)(c.x[j] == Q-1 ? 255 : c.x[j]);
        record("ball" LEVEL, n, packet, packet[0] ? 1+N : 1);
    }
}

int main(void) {
    uint8_t input[66 + HEAD + LP_MAX_MESSAGE], msg[LP_MAX_MESSAGE], got[LP_MAX_MESSAGE];
    uint8_t sig[LP_SIGNATURE];
    int32_t lo[Z], z[Z], r[W] = {0}, v[W] = {0};
    uint32_t visits[3];

    for (unsigned i = 0; i < sizeof msg; ++i) msg[i] = (uint8_t)(13*i+7);
    memcpy(input, msg, 64);
    input[64] = input[65] = 0;
    memcpy(sig, msg, SEED);
    sampling();
#if LP_ML_DSA == 44
    uint8_t high_bytes[64+HIGH_BYTES] = {0};
    memcpy(high_bytes, msg, 64);
    for (unsigned j = 0; j < W; ++j)
        put_field(high_bytes+64, j, HIGH_BITS, (5*j+3)%HIGH_DIGITS);
    record("challenge44", 256, high_bytes, sizeof high_bytes);
#endif
    for (unsigned i = 0; i < W; i += (LP_ML_DSA == 44 ? 13 : 29)) {
        r[i] = LP_ML_DSA == 44 ? 95000 : 261500;
        v[i] = 500;
    }
    for (unsigned t = 0; t < 256; ++t) {
        uint8_t tag = (uint8_t)t;
        size_t n = lp_bytes(tag);
        printf("tag" MODE " %u %zu\n", t, n);
        if (!n) continue;
        assert(n <= sizeof msg);
        frame(input + 66, tag, msg, n);
        record("message" MODE, 256, input, 66+HEAD+n);
        assert(encode(tag, msg, lo));
        for (unsigned j = 0; j < Z; ++j)
            z[j] = lo[j] + (j%2 == 0 ? 0 : width(tag)-1);
        assert(finish_trial(z, lo, width(tag), r, v, sig+SEED, visits));
        assert(decode(tag, sig+SEED, got));
        assert(memcmp(got, msg, n) == 0);
        record("signature" MODE, t, sig, sizeof sig);
    }
    return 0;
}
