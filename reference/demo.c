/* Research demo with a disposable key and a public test pattern. */
#include "latticepost.h"
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
#if LP_ML_DSA == 44
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--413") && strcmp(argv[1], "--425"))) {
        fputs("Usage: demo44 [--413|--425]\n", stderr);
        return 1;
    }
    uint8_t tag = argc == 2 ? 10 : 6;
    /* Example application convention. The tag alone denotes 425 bytes. */
    size_t padding = argc == 2 && !strcmp(argv[1], "--413") ? 12 : 0;
#else
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--640") != 0)) {
        fputs("Usage: demo [--640]\n", stderr);
        return 1;
    }
    uint8_t tag = argc == 2 ? 16 : 6;
    size_t padding = 0;
#endif
    uint64_t limit = tag == 6 ? 4096 : 131072;
    uint8_t pk[LP_PUBLIC], sig[LP_SIGNATURE], input[640] = {0}, output[640];
    size_t len = lp_bytes(tag);
    if (len <= padding || len > sizeof input) return 1;
    for (size_t i = 0; i < len-padding; ++i) input[i] = (uint8_t)i;
    lp_signer *key = lp_new(limit, pk, sizeof pk);
    if (!key) {
        fputs("Unable to generate and check the test key.\n", stderr);
        return 1;
    }
    int status = lp_sign(key, tag, input, len, limit, sig, sizeof sig);
    lp_free(key);
    if (status == LP_EXHAUSTED) {
        fputs("Attempt budget exhausted.\n", stderr);
        return 2;
    }
    if (status != LP_OK ||
        lp_recover(pk, sizeof pk, tag, sig, sizeof sig, output, len) != LP_OK ||
        memcmp(output, input, len) != 0) {
        fputs("Signing or verified recovery failed.\n", stderr);
        return 1;
    }
    if (padding) printf("Application payload of %zu bytes plus %zu zero bytes. ", len-padding, padding);
    printf("Verified and recovered %zu bytes from a %zu-byte signature.\n", len, sizeof sig);
    return 0;
}
