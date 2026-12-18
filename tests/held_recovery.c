/* Public API conformance for a single disposable key, with independent
 * OpenSSL verification of the original frame. Only counters leave the process.
 * The build mode is fixed at compile time. */
#include "../reference/latticepost.h"
#include <openssl/evp.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { JOBS = 64, GROUP = 8, FINAL_LIMIT = 131072 };
static const unsigned caps[] = {1, 32, 512, 4096, FINAL_LIMIT};
struct job { uint8_t tag; size_t used; };
#if LP_ML_DSA == 44
#define ALGORITHM "ML-DSA-44"
static const uint8_t prefix[] = "Test only / ML-DSA-44 recovery / v1.0";
static const struct job jobs[] = {
    {1,128}, {2,256}, {6,330}, {8,384}, {10,413}, {10,425}, {12,458}, {14,487}
};
#else
#define ALGORITHM "ML-DSA-65"
static const uint8_t prefix[] = "Test only / ML-DSA-65 recovery / v1";
static const struct job jobs[] = {
    {1,160}, {2,320}, {6,413}, {8,480}, {10,531}, {12,573}, {14,609}, {16,640}
};
#endif
_Static_assert(sizeof jobs / sizeof jobs[0] * GROUP == JOBS, "job count");

static int clear_output(const uint8_t *s, size_t len) {
    for (size_t i = 0; i < len; ++i) if (s[i]) return 0;
    return 1;
}

/* Verify the original input. Neither the recovered buffer nor the reference
 * frame constructor is used by this independent call. The prefix includes NUL. */
static int direct(const uint8_t *pk, uint8_t tag, const uint8_t *msg,
                  size_t len, const uint8_t *sig) {
    uint8_t frame[sizeof prefix + 1 + LP_MAX_MESSAGE];
    memcpy(frame, prefix, sizeof prefix);
    frame[sizeof prefix] = tag;
    memcpy(frame + sizeof prefix + 1, msg, len);
    EVP_PKEY *key = EVP_PKEY_new_raw_public_key_ex(NULL, ALGORITHM, NULL, pk, LP_PUBLIC);
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    int ok = key && ctx && EVP_DigestVerifyInit(ctx, NULL, NULL, NULL, key) == 1 &&
             EVP_DigestVerify(ctx, sig, LP_SIGNATURE, frame, sizeof prefix + 1 + len) == 1;
    EVP_MD_CTX_free(ctx);
    EVP_PKEY_free(key);
    return ok;
}

static int request(lp_signer *key, const uint8_t *pk, unsigned i, unsigned *result) {
    struct job j = jobs[i/GROUP];
    size_t len = lp_bytes(j.tag);
    size_t padded = j.used + (size_t)(LP_ML_DSA == 44 && j.used == 413)*12u;
    if (!len || len != padded || len > LP_MAX_MESSAGE) return 0;
    uint8_t msg[LP_MAX_MESSAGE] = {0}, got[LP_MAX_MESSAGE], sig[LP_SIGNATURE];
    unsigned r = i%GROUP;
    unsigned variant = r < 4 ? 0u : r-3u;
    for (size_t k = 0; k < j.used; ++k)
        msg[k] = (uint8_t)(k*73u + k/13u + 11u*j.tag + 29u*variant);
    memset(sig, 0x55, sizeof sig);
    if (lp_sign(key, j.tag, msg, len-1, 1, sig, sizeof sig) != LP_INVALID ||
        !clear_output(sig, sizeof sig)) return 0;
    memset(sig, 0x55, sizeof sig);
    if (lp_sign(key, j.tag, msg, len, 0, sig, sizeof sig) != LP_EXHAUSTED ||
        !clear_output(sig, sizeof sig)) return 0;
    unsigned prior = 0;
    *result = 0;
    for (size_t u = 0; u < sizeof caps/sizeof caps[0]; ++u) {
        memset(sig, 0x55, sizeof sig);
        int rc = lp_sign(key, j.tag, msg, len, caps[u]-prior, sig, sizeof sig);
        if (rc == LP_OK) {
            memset(got, 0x55, sizeof got);
            if (lp_recover(pk, LP_PUBLIC, j.tag, sig, sizeof sig, got, len) != LP_OK ||
                memcmp(msg, got, len) || !direct(pk, j.tag, msg, len, sig)) return 0;
            *result = caps[u];
            break;
        }
        if (rc != LP_EXHAUSTED || !clear_output(sig, sizeof sig)) return 0;
        prior = caps[u];
    }
    return 1;
}

int main(void) {
    unsigned result[JOBS];
    uint8_t pk[LP_PUBLIC];
    lp_signer *key = lp_new((uint64_t)JOBS*FINAL_LIMIT, pk, sizeof pk);
    if (!key) return 1;
    for (unsigned i = 0; i < JOBS; ++i) {
        if (!request(key, pk, i, &result[i])) {
            fprintf(stderr, "Public API conformance failure on request %u\n", i);
            lp_free(key);
            return 1;
        }
    }
    lp_free(key);
    for (unsigned i = 0; i < JOBS; ++i)
        if (printf("%d,%u,%u,%zu,%s,%u\n", LP_ML_DSA, i, (unsigned)jobs[i/GROUP].tag,
                   jobs[i/GROUP].used, i%GROUP < 4 ? "repeated" : "varied", result[i]) < 0)
            return 1;
    return fflush(stdout) == 0 ? 0 : 1;
}
