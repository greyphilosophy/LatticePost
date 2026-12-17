/* Integer-only research reference. See README.md for its threat model. */
#include "latticepost.h"
#include <limits.h>
#include <string.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/rand.h>
#include "checks.h"

_Static_assert(CHAR_BIT == 8 && sizeof(int) >= 4, "requires 8-bit bytes and >=32-bit int");
enum { WORDS = Z+45, MASK_BYTES = 4*WORDS, CHALLENGE_BYTES = 256 };
/* The longer 44 label keeps the 729-byte profile's digest input distinct
 * in length from the 832-byte commitment hash input. */
static const uint8_t label[] = "Test only / " LP_ALGORITHM " recovery / " LP_VERSION;
enum { HEAD = sizeof label + 1 }; /* Includes NUL and tag. */
_Static_assert(HEAD == (LP_ML_DSA == 44 ? 39 : 37), "frame prefix");

typedef struct { uint32_t x[N]; } poly;
struct lp_signer {
    uint64_t left;
    uint8_t pk[LP_PUBLIC], tr[64];
    poly root, a[K][L], s1[L], s2[K], t0[K];
};

/* All large private working arrays are owned by a clear-on-free allocation. */
typedef struct {
    uint8_t prefix[66 + HEAD + LP_MAX_MESSAGE], hash[64 + HIGH_BYTES];
    int32_t lo[Z];
    struct {
        uint8_t random[MASK_BYTES], stream[CHALLENGE_BYTES], sig[LP_SIGNATURE];
        uint32_t offsets[Z], visits[3];
        int32_t z[Z], r[W], v[W];
        poly y[L], w[K], c, tmp;
    } trial;
} work;

static unsigned radix(uint8_t tag) {
    if (tag == 1 || tag == 2) return 2u * tag;
    if (tag == 255) return 512;
    return (tag >= 6 && tag <= 64 && !(tag & 1u)) ? tag : 0;
}

size_t lp_bytes(uint8_t tag) {
    /* floor(log_256(k^Z)), checked by exact integer powers in tests. */
    static const uint16_t bytes[] = {
#if LP_ML_DSA == 44
        0, 128, 256, 330, 384, 425, 458, 487, 512, 533, 553, 570,
        586, 601, 615, 628, 640, 651, 661, 671, 681, 690, 698, 707,
        714, 722, 729, 736, 743, 749, 756, 762, 768, 1152
#else
        0, 160, 320, 413, 480, 531, 573, 609, 640, 667, 691, 713,
        733, 752, 769, 785, 800, 813, 827, 839, 851, 862, 873, 883,
        893, 903, 912, 920, 929, 937, 945, 952, 960, 1440
#endif
    };
    unsigned k = radix(tag);
    return bytes[k == 512 ? 33 : k/2];
}

static int32_t width(uint8_t tag) {
    return MAX_Z / (int32_t)(radix(tag)/2);
}

/* The message, length and tag are public. All digits, including leading
 * zeroes, participate. The largest division numerator is 512*256 - 1. */
static int encode(uint8_t tag, const uint8_t *msg, int32_t lo[Z]) {
    uint8_t a[LP_MAX_MESSAGE];
    size_t len = lp_bytes(tag);
    unsigned k = radix(tag);
    int32_t span = width(tag);
    memcpy(a, msg, len);
    for (unsigned i = 0; i < Z; ++i) {
        unsigned digit = 0;
        for (size_t j = len; j-- > 0;) {
            unsigned word = 256*digit + a[j];
            a[j] = (uint8_t)(word / k);
            digit = word % k;
        }
        int32_t u = (int32_t)digit - (int32_t)(k/2);
        lo[i] = u*span + (u >= 0);
    }
    unsigned bad = 0;
    for (size_t j = 0; j < len; ++j) bad |= a[j];
    OPENSSL_cleanse(a, sizeof a);
    return bad == 0;
}

/* Read 3, 4, 10, 13, 18 or 20 little-endian bits without an extra final byte. */
static uint32_t field(const uint8_t *p, unsigned i, unsigned bits) {
    unsigned off = i * bits;
    p += off/8;
    unsigned skip = off & 7u;
    uint32_t v = p[0];
    if (bits + skip > 8) v |= (uint32_t)p[1] << 8;
    if (bits + skip > 16) v |= (uint32_t)p[2] << 16;
    return (v >> skip) & ((1u << bits)-1u);
}

/* Public verification path. Reject noncanonical digits and high carries. */
static int decode(uint8_t tag, const uint8_t *response, uint8_t *msg) {
    unsigned k = radix(tag), span = (unsigned)width(tag);
    size_t len = lp_bytes(tag);
    memset(msg, 0, len);
    for (unsigned i = Z; i-- > 0;) {
        int32_t z = GAMMA1 - (int32_t)field(response, i, Z_BITS);
        unsigned mag = (unsigned)(z < 0 ? -z : z);
        if (!mag || mag > (k/2)*span) return 0;
        unsigned d = (mag-1)/span;
        unsigned carry = z > 0 ? k/2 + d : k/2 - 1 - d;
        for (size_t j = 0; j < len; ++j) {
            carry += k*msg[j];
            msg[j] = (uint8_t)carry;
            carry >>= 8;
        }
        if (carry) return 0;
    }
    return 1;
}

static void frame(uint8_t *out, uint8_t tag, const uint8_t *msg, size_t len) {
    memcpy(out, label, sizeof label);
    out[sizeof label] = tag;
    memcpy(out + HEAD, msg, len);
}

int lp_recover(const uint8_t *pk, size_t pk_len, uint8_t tag, const uint8_t *sig,
               size_t sig_len, uint8_t *msg, size_t len) {
    uint8_t input[HEAD + LP_MAX_MESSAGE];
    if (!msg) return LP_INVALID;
    memset(msg, 0, len);
    if (!pk || !sig || pk_len != LP_PUBLIC || sig_len != LP_SIGNATURE ||
        !len || len != lp_bytes(tag)) return LP_INVALID;
    memcpy(input, label, sizeof label);
    input[sizeof label] = tag;
    int status = LP_INVALID;
    if (decode(tag, sig + SEED, input + HEAD)) {
        EVP_PKEY *pub = EVP_PKEY_new_raw_public_key_ex(NULL, LP_ALGORITHM, NULL, pk, pk_len);
        EVP_MD_CTX *ctx = EVP_MD_CTX_new();
        status = LP_ERROR;
        if (pub && ctx && EVP_DigestVerifyInit(ctx, NULL, NULL, NULL, pub) == 1) {
            int ok = EVP_DigestVerify(ctx, sig, sig_len, input, HEAD + len);
            if (ok == 1) {
                memcpy(msg, input + HEAD, len);
                status = LP_OK;
            } else if (ok == 0) status = LP_INVALID;
        }
        EVP_MD_CTX_free(ctx);
        EVP_PKEY_free(pub);
    }
    OPENSSL_cleanse(input, sizeof input);
    return status;
}

static int xof(const EVP_MD *md, const uint8_t *in, size_t len, uint8_t *out, size_t n) {
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    int ok = ctx && md && EVP_DigestInit_ex(ctx, md, NULL) == 1 &&
             EVP_DigestUpdate(ctx, in, len) == 1 && EVP_DigestFinalXOF(ctx, out, n) == 1;
    EVP_MD_CTX_free(ctx);
    return ok;
}

static uint32_t mul(uint32_t a, uint32_t b) {
    /* Canonical inputs, product below 2^46, constant public modulus. */
    return (uint32_t)(((uint64_t)a*b) % Q);
}

static int32_t center(uint32_t a) {
    return (int32_t)a - (int32_t)(a > Q/2)*Q;
}

static void roots(poly *r) {
    uint32_t x = 1;
    for (unsigned i = 0; i < N; ++i) {
        unsigned j = 0;
        for (unsigned b = 0; b < 8; ++b) j = 2*j + ((i >> b) & 1u);
        r->x[j] = x;
        x = mul(x, 1753);
    }
}

static void ntt(poly *p, const poly *r) {
    unsigned m = 0;
    for (unsigned len = 128; len; len >>= 1) {
        for (unsigned start = 0; start < N; start += 2*len) {
            uint32_t a = r->x[++m];
            for (unsigned j = start; j < start + len; ++j) {
                uint32_t u = p->x[j], v = mul(p->x[j + len], a);
                p->x[j] = subtract_q(u + v);
                p->x[j + len] = subtract_q(u + Q - v);
            }
        }
    }
}

static void inverse(poly *p, const poly *r) {
    unsigned m = N;
    for (unsigned len = 1; len < N; len <<= 1) {
        for (unsigned start = 0; start < N; start += 2*len) {
            uint32_t a = Q - r->x[--m];
            for (unsigned j = start; j < start + len; ++j) {
                uint32_t u = p->x[j], v = p->x[j + len];
                p->x[j] = subtract_q(u + v);
                p->x[j + len] = mul(subtract_q(u + Q - v), a);
            }
        }
    }
    for (unsigned j = 0; j < N; ++j) p->x[j] = mul(p->x[j], 8347681);
}

static void dot(poly *out, const poly row[L], const poly y[L], const poly *r) {
    for (unsigned i = 0; i < N; ++i) {
        uint32_t sum = 0;
        for (unsigned j = 0; j < L; ++j)
            sum = subtract_q(sum + mul(row[j].x[i], y[j].x[i]));
        out->x[i] = sum;
    }
    inverse(out, r);
}

static void product(poly *out, const poly *a, const poly *c, const poly *r) {
    for (unsigned i = 0; i < N; ++i) out->x[i] = mul(a->x[i], c->x[i]);
    inverse(out, r);
}

/* Public matrix rejection sampling. Its variable access pattern depends
 * only on rho in the public key. Entries are already in NTT order. */
static int expand_matrix(lp_signer *key) {
    uint8_t in[34], bytes[1024];
    memcpy(in, key->pk, 32);
    for (unsigned i = 0; i < K; ++i) {
        for (unsigned j = 0; j < L; ++j) {
            in[32] = (uint8_t)j;
            in[33] = (uint8_t)i;
            if (!xof(EVP_shake128(), in, sizeof in, bytes, sizeof bytes)) return 0;
            unsigned n = 0;
            for (unsigned k = 0; n < N && k + 2 < sizeof bytes; k += 3) {
                uint32_t a = bytes[k] | ((uint32_t)bytes[k+1] << 8) |
                             (((uint32_t)bytes[k+2] & 127u) << 16);
                if (a < Q) key->a[i][j].x[n++] = a;
            }
            if (n != N) return 0;
        }
    }
    return 1;
}

/* Require the expanded ML-DSA format. Check rho, tr, short-coefficient
 * ranges and both parts of A s1 + s2 against the provider output. */
static int expand_key(lp_signer *key, const uint8_t raw[SK]) {
    roots(&key->root);
    if (!expand_matrix(key) ||
        !xof(EVP_shake256(), key->pk, LP_PUBLIC, key->tr, sizeof key->tr)) return 0;
    uint32_t bad = (CRYPTO_memcmp(raw, key->pk, 32) != 0) |
                   (CRYPTO_memcmp(raw+64, key->tr, 64) != 0);
    for (unsigned i = 0; i < L+K; ++i) {
        poly *p = i < L ? &key->s1[i] : &key->s2[i-L];
        for (unsigned j = 0; j < N; ++j) {
            uint32_t t = field(raw+128, i*N+j, SHORT_BITS);
            bad |= t > 2*ETA;
            p->x[j] = reduce(ETA - (int32_t)t);
        }
        if (i < L) ntt(p, &key->root);
    }
    poly tmp;
    for (unsigned i = 0; i < K; ++i) {
        dot(&tmp, key->a[i], key->s1, &key->root);
        for (unsigned j = 0; j < N; ++j) {
            uint32_t x = subtract_q(tmp.x[j] + key->s2[i].x[j]);
            uint32_t top = field(key->pk+32, i*N+j, 10);
            int32_t low = 4096 - (int32_t)field(raw+T0_OFFSET, i*N+j, 13);
            bad |= ((x+4095) >> 13) != top;
            bad |= (int32_t)x - (int32_t)(8192*top) != low;
            key->t0[i].x[j] = reduce(low);
        }
        ntt(&key->s2[i], &key->root);
        ntt(&key->t0[i], &key->root);
    }
    OPENSSL_cleanse(&tmp, sizeof tmp);
    return bad == 0;
}

void lp_free(lp_signer *key) {
    OPENSSL_clear_free(key, sizeof *key);
}

lp_signer *lp_new(uint64_t budget, uint8_t *pk, size_t len) {
    if (!pk) return NULL;
    memset(pk, 0, len);
    if (!budget || len != LP_PUBLIC) return NULL;
    lp_signer *key = OPENSSL_zalloc(sizeof *key);
    uint8_t *raw = OPENSSL_malloc(SK);
    EVP_PKEY *pair = EVP_PKEY_Q_keygen(NULL, NULL, LP_ALGORITHM);
    size_t n = SK;
    int ok = key && raw && pair &&
        EVP_PKEY_get_raw_public_key(pair, key->pk, &len) == 1 && len == LP_PUBLIC &&
        EVP_PKEY_get_raw_private_key(pair, raw, &n) == 1 && n == SK &&
        expand_key(key, raw);
    EVP_PKEY_free(pair);
    OPENSSL_clear_free(raw, SK);
    if (!ok) {
        lp_free(key);
        return NULL;
    }
    memcpy(pk, key->pk, LP_PUBLIC);
    key->left = budget;
    return key;
}

/* For fixed public s, the floor reciprocal underestimates word/s by
 * less than one before rounding, so one correction suffices. */
static uint32_t residue(uint32_t word, uint32_t s, uint32_t reciprocal) {
    uint32_t guess = (uint32_t)(((uint64_t)word*reciprocal) >> 32);
    uint32_t rem = word - guess*s;
    return rem - (uint32_t)(rem >= s)*s;
}

static uint32_t sample(const uint8_t bytes[MASK_BYTES], uint32_t s, uint32_t out[Z]) {
    uint32_t reciprocal = (uint32_t)((UINT64_C(1) << 32)/s);
    uint64_t cut = (uint64_t)reciprocal*s;
    uint32_t skipped = 0;
    memset(out, 0, Z*sizeof *out);
    for (unsigned i = 0; i < WORDS; ++i) {
        const uint8_t *p = bytes + 4*i;
        uint32_t x = p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) |
                     ((uint32_t)p[3] << 24);
        uint32_t take = (uint64_t)x < cut;
        uint32_t value = residue(x, s, reciprocal);
        /* A successful draw skips at most 45 words. Scan all possible
         * destinations. The bounds depend only on the public word index. */
        unsigned first = i < Z ? 0 : i - Z + 1;
        for (unsigned j = first; j <= WORDS-Z && j <= i; ++j)
            out[i-j] |= value & (0u - (take & (uint32_t)(skipped == j)));
        skipped += 1u - take;
    }
    return skipped <= WORDS-Z;
}

/* SampleInBall with fixed input size. Both c[j] and c[i] are private
 * locations, including the case i == j. Scan every coefficient twice. */
static uint32_t challenge(const uint8_t bytes[CHALLENGE_BYTES], poly *c) {
    uint64_t signs = 0;
    for (unsigned k = 0; k < 8; ++k) signs |= (uint64_t)bytes[k] << (8*k);
    memset(c, 0, sizeof *c);
    unsigned count = 0;
    for (unsigned b = 8; b < CHALLENGE_BYTES; ++b) {
        unsigned i = N-TAU+count, j = bytes[b];
        uint32_t take = (uint32_t)(count < TAU) & (uint32_t)(j <= i);
        uint32_t sign = 1u + (Q-2u)*(uint32_t)((signs >> count) & 1u);
        uint32_t prev = 0;
        for (unsigned k = 0; k < N; ++k) prev |= c->x[k] & (0u - (uint32_t)(j == k));
        for (unsigned k = 0; k < N; ++k) {
            uint32_t mi = 0u - (take & (uint32_t)(i == k));
            uint32_t mj = 0u - (take & (uint32_t)(j == k));
            uint32_t v = (c->x[k] & ~mi) | (prev & mi);
            c->x[k] = (v & ~mj) | (sign & mj);
        }
        count += take;
    }
    return count == TAU;
}

/* A draw exhausts a finite buffer only on a fatal error. A normal
 * rejection has one result and performs every polynomial product. */
static int attempt(const lp_signer *key, int32_t span, work *w) {
    uint32_t full = sample(w->trial.random, (uint32_t)span + 2*BETA, w->trial.offsets);
    for (unsigned i = 0; i < L; ++i) {
        for (unsigned j = 0; j < N; ++j) {
            unsigned k = N*i+j;
            int32_t y = w->lo[k] - BETA + (int32_t)w->trial.offsets[k];
            w->trial.z[k] = y;
            w->trial.y[i].x[j] = reduce(y);
        }
        ntt(&w->trial.y[i], &key->root);
    }
    memset(w->hash + 64, 0, HIGH_BYTES);
    for (unsigned i = 0; i < K; ++i) {
        dot(&w->trial.w[i], key->a[i], w->trial.y, &key->root);
        for (unsigned j = 0; j < N; ++j)
            put_field(w->hash + 64, N*i+j, HIGH_BITS, high(w->trial.w[i].x[j]));
    }
    if (!xof(EVP_shake256(), w->hash, sizeof w->hash, w->trial.sig, SEED) ||
        !xof(EVP_shake256(), w->trial.sig, SEED, w->trial.stream, CHALLENGE_BYTES))
        return LP_ERROR;
    full &= challenge(w->trial.stream, &w->trial.c);
    ntt(&w->trial.c, &key->root);
    for (unsigned i = 0; i < L; ++i) {
        product(&w->trial.tmp, &key->s1[i], &w->trial.c, &key->root);
        for (unsigned j = 0; j < N; ++j)
            w->trial.z[N*i+j] += center(w->trial.tmp.x[j]);
    }
    for (unsigned i = 0; i < K; ++i) {
        product(&w->trial.tmp, &key->s2[i], &w->trial.c, &key->root);
        for (unsigned j = 0; j < N; ++j)
            w->trial.r[N*i+j] = (int32_t)w->trial.w[i].x[j] - center(w->trial.tmp.x[j]);
        product(&w->trial.tmp, &key->t0[i], &w->trial.c, &key->root);
        for (unsigned j = 0; j < N; ++j)
            w->trial.v[N*i+j] = center(w->trial.tmp.x[j]);
    }
    uint32_t ok = finish_trial(w->trial.z, w->lo, span, w->trial.r, w->trial.v,
                               w->trial.sig + SEED, w->trial.visits);
    return full ? (int)ok : LP_ERROR;
}

int lp_sign(lp_signer *key, uint8_t tag, const uint8_t *msg, size_t len,
            uint64_t limit, uint8_t *sig, size_t sig_len) {
    if (!sig) return LP_INVALID;
    memset(sig, 0, sig_len);
    if (!key || !msg || sig_len != LP_SIGNATURE || !len || len != lp_bytes(tag))
        return LP_INVALID;
    if (!limit || !key->left) return LP_EXHAUSTED;
    int status = LP_ERROR;
    work *w = OPENSSL_zalloc(sizeof *w);
    if (!w) goto done;
    memcpy(w->prefix, key->tr, 64);
    /* Empty ML-DSA context, pure mode. Bytes 64 and 65 are zero. */
    frame(w->prefix + 66, tag, msg, len);
    if (!encode(tag, msg, w->lo) ||
        !xof(EVP_shake256(), w->prefix, 66+HEAD+len, w->hash, 64)) goto done;
    status = LP_EXHAUSTED;
    while (limit && key->left) {
        --limit;
        --key->left;
        if (RAND_priv_bytes(w->trial.random, MASK_BYTES) != 1) {
            status = LP_ERROR;
            break;
        }
        int result = attempt(key, width(tag), w);
        if (result == LP_OK) {
            /* Reconstruct and independently verify with the public key.
             * Reuse the prefix allocation after its last read. */
            int verified = lp_recover(key->pk, LP_PUBLIC, tag, w->trial.sig,
                                      LP_SIGNATURE, w->prefix, len);
            if (verified == LP_OK && CRYPTO_memcmp(w->prefix, msg, len) == 0) {
                memcpy(sig, w->trial.sig, LP_SIGNATURE);
                status = LP_OK;
            } else status = LP_ERROR;
            break;
        }
        if (result == LP_ERROR) {
            status = LP_ERROR;
            break;
        }
        OPENSSL_cleanse(&w->trial, sizeof w->trial);
        OPENSSL_cleanse(w->hash + 64, HIGH_BYTES);
    }
done:
    OPENSSL_clear_free(w, sizeof *w);
    if (status == LP_ERROR) key->left = 0;
    return status;
}
