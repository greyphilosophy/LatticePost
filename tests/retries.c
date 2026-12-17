/* Optional signing study. Include the reference only to read the attempt
 * counter. Record counts, never keys, messages or signatures. */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "../reference/latticepost.c"

enum { SAMPLES = 32, CAP = 131072 };
#if LP_ML_DSA == 44
static const uint8_t tags[] = {1, 2, 6, 8, 10};
#else
static const uint8_t tags[] = {1, 2, 6, 8, 10, 12, 14, 16};
#endif

static int study(unsigned sample, lp_signer *key, const uint8_t *pk) {
    uint8_t input[LP_MAX_MESSAGE], output[LP_MAX_MESSAGE], sig[LP_SIGNATURE];
    for (size_t i = 0; i < sizeof tags / sizeof tags[0]; ++i) {
        uint8_t tag = tags[i];
        size_t len = lp_bytes(tag);
        if (!len || len > sizeof input || RAND_bytes(input, (int)len) != 1) return 0;
        uint64_t before = key->left;
        if (before < CAP) return 0;
        int result = lp_sign(key, tag, input, len, CAP, sig, sizeof sig);
        uint64_t used = before - key->left;
        if (!used || used > CAP) return 0;
        if (result == LP_OK) {
            if (lp_recover(pk, LP_PUBLIC, tag, sig, sizeof sig, output, len) != LP_OK ||
                memcmp(input, output, len) != 0) return 0;
        } else if (result != LP_EXHAUSTED || used != CAP) return 0;
        if (printf("%u,%u,%zu,%" PRIu64 ",%d\n", sample, (unsigned)tag, len,
                   used, result == LP_OK) < 0) return 0;
    }
    return 1;
}

int main(void) {
    uint8_t pk[LP_PUBLIC];
    if (puts("sample,tag,bytes,attempts,verified") < 0) return 1;
    for (unsigned i = 1; i <= SAMPLES; ++i) {
        lp_signer *key = lp_new(CAP * (sizeof tags / sizeof tags[0]), pk, sizeof pk);
        if (!key) return 1;
        int ok = study(i, key, pk);
        lp_free(key);
        if (!ok || fflush(stdout) != 0) return 1;
    }
    return 0;
}
