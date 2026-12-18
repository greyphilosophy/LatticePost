/* Public synthetic inputs only. Check interval endpoints, both kinds of
 * response failure and a rejection after all response checks have passed. */
#ifdef NDEBUG
#error "This test requires assertions"
#endif
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include "../reference/latticepost.c"

int main(void) {
    uint8_t msg[LP_MAX_MESSAGE], out[LP_MAX_MESSAGE], trial[LP_SIGNATURE];
    int32_t lo[Z], z[Z], r[W] = {0}, v[W] = {0};
    uint32_t visits[3];
    for (size_t j = 0; j < sizeof msg; ++j) msg[j] = (uint8_t)(13*j+7);
    for (unsigned j = 0; j < SEED; ++j) trial[j] = (uint8_t)(17*j+9);
    for (unsigned t = 0; t < 256; ++t) {
        uint8_t tag = (uint8_t)t;
        size_t len = lp_bytes(tag);
        if (!len) continue;
        const int32_t span = width(tag);
        assert(encode(tag, msg, lo));
        printf("%u lower ", t);
        for (unsigned j = 0; j < Z; ++j)
            printf("%" PRId32 "%c", lo[j], j+1 == Z ? '\n' : ',');
        for (unsigned test = 0; test < 5; ++test) {
            for (unsigned j = 0; j < Z; ++j) z[j] = lo[j] + (test == 1 ? span-1 : 0);
            if (test == 2) --z[0];
            if (test == 3) z[Z-1] += span;
            v[0] = test == 4 ? GAMMA : 0;
            memset(trial+SEED, 0xa5, SUFFIX);
            uint32_t ok = finish_trial(z, lo, span, r, v, trial+SEED, visits);
            assert(ok == (test < 2));
            assert(visits[0] == Z && visits[1] == W && visits[2] == W*OMEGA);
            if (ok) {
                assert(decode(tag, trial+SEED, out));
                assert(memcmp(out, msg, len) == 0);
            } else {
                for (size_t j = SEED; j < sizeof trial; ++j) assert(trial[j] == 0);
            }
            printf("%u %u %" PRIu32 " ", t, test, ok);
            for (size_t j = 0; j < sizeof trial; ++j) printf("%02x", (unsigned)trial[j]);
            putchar('\n');
        }
    }
    return 0;
}
