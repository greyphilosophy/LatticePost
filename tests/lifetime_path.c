/* Constructor path on synthetic public bytes. The key generation and
 * export boundary is a test provider. All real pointers stay in process. */
#ifdef NDEBUG
#error "This test requires assertions"
#endif
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/rand.h>
#include "../reference/latticepost.h"
#include "../reference/params.h"

static int mask, pub_rc, raw_rc, pub_delta, raw_delta, fault;
static unsigned calls;
static void *signer, *scratch;
static EVP_PKEY *pair;
static uint8_t pub[LP_PUBLIC], secret[SK];
static size_t signer_size;
static char logbook[48];
static unsigned at;

static void record(char c) {
    assert(at+1 < sizeof logbook);
    logbook[at++] = c;
    logbook[at] = 0;
}

static void *allocate(size_t n, const char *file, int line) {
    record('K');
    assert(!signer && n == signer_size);
    if (mask & 1) assert((signer = CRYPTO_zalloc(n, file, line)));
    return signer;
}

static void *raw_alloc(size_t n, const char *file, int line) {
    record('R');
    assert(!scratch && n == SK);
    if (mask & 2) assert((scratch = CRYPTO_malloc(n, file, line)));
    return scratch;
}

static EVP_PKEY *generate(OSSL_LIB_CTX *ctx, const char *props, const char *type, ...) {
    record('G');
    assert(!ctx && !props && !strcmp(type, LP_ALGORITHM) && !pair);
    if (mask & 4) assert((pair = EVP_PKEY_new()));
    return pair;
}

static int export_public(const EVP_PKEY *p, unsigned char *out, size_t *n) {
    record('P');
    assert(p && p == pair && signer && scratch && *n == LP_PUBLIC);
    memcpy(out, pub, LP_PUBLIC);
    *n = (size_t)(LP_PUBLIC+pub_delta);
    return pub_rc;
}

static int export_private(const EVP_PKEY *p, unsigned char *out, size_t *n) {
    record('S');
    assert(p && p == pair && signer && scratch && out == scratch && *n == SK);
    memcpy(out, secret, SK);
    *n = (size_t)(SK+raw_delta);
    return raw_rc;
}

static int test_xof(EVP_MD_CTX *ctx, unsigned char *out, size_t n) {
    ++calls;
    if (calls == 1) record('E');
    assert(n == (calls <= K*L ? 1024u : 64u));
    if ((fault == 1 && calls == 1) || (fault == 2 && calls == K*L) ||
        (fault == 3 && calls == K*L+1)) return 0;
    if (fault == 4 && calls == 1) { memset(out, 255, n); return 1; }
    return EVP_DigestFinalXOF(ctx, out, n);
}

static void free_pair(EVP_PKEY *p) {
    record('F');
    assert(p == pair);
    EVP_PKEY_free(p);
    pair = NULL;
}

static void clear_free(void *p, size_t n, const char *file, int line) {
    if (n == SK) {
        record('W');
        assert(p == scratch);
        scratch = NULL;
    } else {
        record('D');
        assert(n == signer_size && p == signer);
        signer = NULL;
    }
    CRYPTO_clear_free(p, n, file, line);
}

#define CRYPTO_zalloc allocate
#define CRYPTO_malloc raw_alloc
#define CRYPTO_clear_free clear_free
#define EVP_PKEY_Q_keygen generate
#define EVP_PKEY_get_raw_public_key export_public
#define EVP_PKEY_get_raw_private_key export_private
#define EVP_PKEY_free free_pair
#define EVP_DigestFinalXOF test_xof
#include "../reference/latticepost.c"

int main(void) {
    signer_size = sizeof(lp_signer);
    assert(signer_size != SK);
    assert(fread(pub, 1, LP_PUBLIC, stdin) == LP_PUBLIC);
    assert(fread(secret, 1, SK, stdin) == SK);
    int writable, delta;
    uint64_t budget;
    int fields;
    while ((fields = scanf("%d%d%" SCNu64 "%d%d%d%d%d%d", &writable, &delta, &budget, &mask,
                           &pub_rc, &pub_delta, &raw_rc, &raw_delta, &fault)) == 9) {
        uint8_t output[LP_PUBLIC+3];
        assert(delta >= -1 && delta <= 1);
        size_t n = (size_t)(LP_PUBLIC+delta);
        memset(output, 0xa5, sizeof output);
        logbook[0] = 0;
        at = calls = 0;
        if (fault == 5) secret[64] ^= 1;
        lp_signer *key = lp_new(budget, writable ? output+1 : NULL, n);
        if (fault == 5) secret[64] ^= 1;
        assert(!pair && !scratch && key == signer);
        int expands = writable && n == LP_PUBLIC && budget && mask == 7 && pub_rc == 1 &&
                      pub_delta == 0 && raw_rc == 1 && raw_delta == 0;
        unsigned hashes = fault == 1 || fault == 4 ? 1u : fault == 2 ? K*L : K*L+1;
        assert(calls == (expands ? hashes : 0u));
        assert(output[0] == 0xa5);
        for (size_t i = 0; i < sizeof output-1; ++i) {
            if (!writable || i >= n) assert(output[1+i] == 0xa5);
            else if (!key) assert(output[1+i] == 0);
            else assert(i < LP_PUBLIC && output[1+i] == pub[i]);
        }
        uint64_t left = 0;
        int ok = key != NULL;
        if (key) {
            left = key->left;
            assert(left && left == budget && !memcmp(key->pk, pub, LP_PUBLIC));
            lp_free(key);
        }
        assert(!signer);
        printf("%d %" PRIu64 " %s\n", ok, left, at ? logbook : "-");
    }
    return fields != EOF || ferror(stdin) || ferror(stdout);
}
