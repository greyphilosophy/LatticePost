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

int main(void) {
    uint8_t input[66 + HEAD + LP_MAX_MESSAGE], msg[LP_MAX_MESSAGE], got[LP_MAX_MESSAGE];
    uint8_t sig[LP_SIGNATURE];
    int32_t lo[Z], z[Z], r[W] = {0}, v[W] = {0};
    uint32_t visits[3];

    for (unsigned i = 0; i < sizeof msg; ++i) msg[i] = (uint8_t)(13*i+7);
    memcpy(input, msg, 64);
    input[64] = input[65] = 0;
    memcpy(sig, msg, SEED);
    for (unsigned i = 0; i < W; i += 29) {
        r[i] = 261500;
        v[i] = 500;
    }
    for (unsigned t = 0; t < 256; ++t) {
        uint8_t tag = (uint8_t)t;
        size_t n = lp_bytes(tag);
        printf("tag %u %zu\n", t, n);
        if (!n) continue;
        assert(n <= sizeof msg);
        frame(input + 66, tag, msg, n);
        record("message", 256, input, 66+HEAD+n);
        assert(encode(tag, msg, lo));
        for (unsigned j = 0; j < Z; ++j)
            z[j] = lo[j] + (j%2 == 0 ? 0 : width(tag)-1);
        assert(finish_trial(z, lo, width(tag), r, v, sig+SEED, visits));
        assert(decode(tag, sig+SEED, got));
        assert(memcmp(got, msg, n) == 0);
        record("signature", t, sig, sizeof sig);
    }
    return 0;
}
