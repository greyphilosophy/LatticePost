/* Public synthetic cases only. Interpose at the provider and copy boundaries.
 * Test handles have distinct addresses. Neither handle is ever dereferenced. */
#ifdef NDEBUG
#error "This test requires assertions"
#endif
#include <assert.h>
#include <ctype.h>
#include <stdio.h>
#include <string.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/rand.h>
#include "latticepost.h"

static unsigned char keys[LP_PUBLIC + 1], signatures[LP_SIGNATURE + 1], outputs[LP_MAX_MESSAGE + 2];
static unsigned char *pk = keys, *sig = signatures, *out = outputs;
static unsigned char frame_bytes[64 + LP_MAX_MESSAGE];
static size_t len, frame_len;
static unsigned char header[11];
static max_align_t key_object, ctx_object;
static char calls[16], decisions[6401];
static size_t nc, nd;

static void event(char c) {
    assert(nc < sizeof calls);
    calls[nc++] = c;
}
#ifdef OBSERVE
static int observe(int site, int result) {
    assert(nd < sizeof decisions);
    decisions[nd++] = (char)(result ? toupper(site) : site);
    return result;
}
#endif

static EVP_PKEY *key(void) { return header[3] ? (EVP_PKEY *)&key_object : NULL; }
static EVP_MD_CTX *context(void) { return header[4] ? (EVP_MD_CTX *)&ctx_object : NULL; }

static EVP_PKEY *load_key(OSSL_LIB_CTX *lib, const char *alg, const char *props,
                          const unsigned char *p, size_t n) {
    assert(!lib && !props && p == pk && n == LP_PUBLIC);
    assert(!strcmp(alg, LP_ML_DSA == 44 ? "ML-DSA-44" : "ML-DSA-65"));
    event('K');
    return key();
}
static EVP_MD_CTX *allocate(void) { event('A'); return context(); }
static int init(EVP_MD_CTX *c, EVP_PKEY_CTX **pc, const EVP_MD *md, void *engine, EVP_PKEY *k) {
    assert(c && c == context() && !pc && !md && !engine && k && k == key());
    event('I');
    return header[5] - 1;
}
static int verify(EVP_MD_CTX *c, const unsigned char *s, size_t n,
                  const unsigned char *input, size_t size) {
    assert(c && c == context() && s == sig && n == LP_SIGNATURE);
    for (size_t j = 0; j < len; j++) assert(out[j] == 0);
    assert(size <= sizeof frame_bytes);
    memcpy(frame_bytes, input, size);
    frame_len = size;
    event('V');
    return header[6] - 1;
}
static void release_context(EVP_MD_CTX *c) { assert(c == context()); event('D'); }
static void release_key(EVP_PKEY *k) { assert(k == key()); event('F'); }
static void cleanse(void *p, size_t n) {
    assert(n == LP_MAX_MESSAGE + (LP_ML_DSA == 44 ? 39 : 37));
    OPENSSL_cleanse(p, n);
    event('W');
}
static void *copy_bytes(void *dst, const void *src, size_t n) {
    if (dst == out) { assert(n == len); event('C'); }
    return memcpy(dst, src, n);
}

#define EVP_PKEY_new_raw_public_key_ex load_key
#define EVP_MD_CTX_new allocate
#define EVP_DigestVerifyInit init
#define EVP_DigestVerify verify
#define EVP_MD_CTX_free release_context
#define EVP_PKEY_free release_key
#define OPENSSL_cleanse cleanse
#define memcpy copy_bytes
#include "latticepost.c"
/* Copies made by the fixture itself are outside the observed call. */
#undef memcpy

static void hex_bytes(const unsigned char *p, size_t n) {
    for (size_t j = 0; j < n; ++j) printf("%02x", (unsigned)p[j]);
}

/* Exercise nonzero offsets within one live object. The two inputs abut
 * the output exactly. Include a guard at both ends even for empty output. */
static void adjacent(size_t pn, size_t sn, int expected, int reversed) {
    unsigned char arena[sizeof keys + sizeof signatures + sizeof outputs + 2];
    memset(arena, 0xa5, sizeof arena);
    size_t start = 1 + (reversed ? sn : pn);
    out = arena + start;
    pk = reversed ? out + len : arena + 1;
    sig = reversed ? arena + 1 : out + len;
    memcpy(pk, keys, pn);
    memcpy(sig, signatures, sn);
    nc = nd = frame_len = 0;
    int status = lp_recover(header[2] == 1 ? NULL : pk, pn, header[1],
                            header[2] == 2 ? NULL : sig, sn,
                            header[2] == 3 ? NULL : out, len);
    assert(status == expected && !memcmp(out, outputs, len));
    assert(!memcmp(pk, keys, pn) && !memcmp(sig, signatures, sn));
    assert(arena[0] == 0xa5);
    for (size_t j = 1 + pn + sn + len; j < sizeof arena; ++j) assert(arena[j] == 0xa5);
    pk = keys;
    sig = signatures;
    out = outputs;
}

int main(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        FILE *f = fopen(argv[i], "rb");
        assert(f && fread(header, 1, sizeof header, f) == sizeof header);
        size_t sn = fread(sig, 1, sizeof signatures, f);
        assert(fgetc(f) == EOF && !ferror(f));
        fclose(f);
        nc = nd = frame_len = 0;
        size_t pn = header[7] + 256u*header[8];
        len = header[9] + 256u*header[10];
        assert(header[0] == LP_ML_DSA && pn <= sizeof keys && len < sizeof outputs);
        memset(out, 0xa5, sizeof outputs);
#ifdef RECORD_MEMORY
        assert(argc == 2);
        log_file = fopen("events.bin", "wb");
        assert(log_file);
#endif
        int status = lp_recover(header[2] == 1 ? NULL : pk, pn, header[1],
                                header[2] == 2 ? NULL : sig, sn,
                                header[2] == 3 ? NULL : out, len);
#ifdef RECORD_MEMORY
        assert(!ferror(log_file) && fclose(log_file) == 0);
        log_file = NULL;
#endif
        printf("%d|", status);
        if (header[2] == 3) putchar('-');
        else hex_bytes(out, len);
        for (size_t j = header[2] == 3 ? 0 : len; j < sizeof outputs; ++j) assert(out[j] == 0xa5);
        putchar('|');
        for (size_t j = 0; j < nc; ++j) {
            putchar(calls[j]);
            if (calls[j] == 'V') hex_bytes(frame_bytes, frame_len);
        }
        putchar('|');
        fwrite(decisions, 1, nd, stdout);
        putchar('\n');
        adjacent(pn, sn, status, 0);
        adjacent(pn, sn, status, 1);
    }
    return 0;
}
