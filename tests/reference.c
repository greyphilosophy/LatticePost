/* White-box tests built separately. No test hooks in the signer.
 * The optional trace uses a public test seed. It never sees a real key. */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/rand.h>
#include <string.h>

/* Restricted to the public fixture in publication_gate(). In that test
 * the real provider must accept before we exercise the caller's error paths. */
static const unsigned char *public_retry, *public_hit;
static size_t public_size;
static unsigned retry_count, public_draws, replies;
static int reported;
enum failure { NORMAL, ALLOCATION, DIGEST, RANDOM_DRAW, SEED_HASH, STREAM_HASH,
               SHORTAGE, CAP_LIMIT, KEY_LIMIT };
static enum failure fault;

static void *workspace;
static size_t workspace_size;
static char work_events[48];
static unsigned event_count;
static void event(char op) {
    assert(event_count+1 < sizeof work_events);
    work_events[event_count++] = op;
    work_events[event_count] = 0;
}

static void *test_alloc(size_t n, const char *file, int line) {
    if (!public_hit) return CRYPTO_zalloc(n, file, line);
    assert(!workspace && !event_count);
    workspace_size = n;
    if (fault != ALLOCATION) {
        workspace = CRYPTO_zalloc(n, file, line);
        assert(workspace);
    }
    event(workspace ? 'A' : 'N');
    return workspace;
}

static void test_drop(void *p, size_t n, const char *file, int line) {
    if (public_hit) {
        assert(workspace == p && workspace_size == n && event_count > 0);
        event('F');
        workspace = NULL;
    }
    CRYPTO_clear_free(p, n, file, line);
}

static void test_cleanse(void *p, size_t n);

static int test_xof(EVP_MD_CTX *ctx, unsigned char *out, size_t n) {
    if (public_hit) {
        if (fault == DIGEST && !public_draws) return 0;
        if (public_draws == retry_count+1 &&
            ((fault == SEED_HASH && n == (LP_ML_DSA == 44 ? 32u : 48u)) || (fault == STREAM_HASH && n == 256))) return 0;
    }
    return EVP_DigestFinalXOF(ctx, out, n);
}

static int checked_verify(EVP_MD_CTX *ctx, const unsigned char *sig, size_t n,
                          const unsigned char *data, size_t len) {
    int actual = EVP_DigestVerify(ctx, sig, n, data, len);
    if (!public_hit) return actual;
    assert(actual == 1);
    ++replies;
    return reported;
}

static int rng_mode;
static unsigned draws;
static int test_random(unsigned char *p, int n) {
    if (public_hit) {
        assert(workspace);
        event('B');
        ++public_draws;
        assert(n > 0 && (size_t)n == public_size && public_draws <= retry_count+1);
        if (public_draws == retry_count+1) {
            if (fault == RANDOM_DRAW) return 0;
            if (fault == SHORTAGE) { memset(p, 255, public_size); return 1; }
        }
        memcpy(p, public_draws <= retry_count ? public_retry : public_hit, public_size);
        return 1;
    }
    ++draws;
    if (rng_mode == 1) return 0;
    if (rng_mode == 2) { memset(p, 255, (size_t)n); return 1; }
    return RAND_priv_bytes(p, n);
}
#define CRYPTO_zalloc test_alloc
#define CRYPTO_clear_free test_drop
#define OPENSSL_cleanse test_cleanse
#define EVP_DigestFinalXOF test_xof
#define EVP_DigestVerify checked_verify
#define RAND_priv_bytes test_random
#include "../reference/latticepost.c"
#undef RAND_priv_bytes
#undef EVP_DigestVerify
#undef EVP_DigestFinalXOF
#undef CRYPTO_zalloc
#undef CRYPTO_clear_free
#undef OPENSSL_cleanse

static void test_cleanse(void *p, size_t n) {
    if (public_hit && workspace) {
        work *w = workspace;
        assert(workspace_size == sizeof *w);
        if (p == &w->trial) {
            assert(n == sizeof w->trial);
            event('T');
        } else if (p == w->hash+64) {
            assert(n == HIGH_BYTES);
            event('H');
        }
    }
    OPENSSL_cleanse(p, n);
}

static void zeroes(const uint8_t *buf, size_t len) {
    for (size_t i = 0; i < len; ++i) assert(buf[i] == 0);
}

static void store32(uint8_t *p, uint32_t n) {
    for (unsigned b = 0; b < 4; ++b) p[b] = (uint8_t)(n >> (8*b));
}

static void masks(unsigned s) {
    uint8_t bytes[MASK_BYTES];
    uint32_t out[Z], expected[Z];
    uint32_t reciprocal = (uint32_t)((UINT64_C(1) << 32)/s);
    uint64_t cut = (uint64_t)reciprocal*s;
    assert(cut < (UINT64_C(1) << 32));
    for (unsigned k = 0; k <= 46; ++k) {
        unsigned used = 0;
        for (unsigned i = 0; i < WORDS; ++i) {
            uint32_t word = i*2654435761u;
            if (i%22 == 0 && i/22 < k) word = (uint32_t)cut;
            else if (word >= cut || i == WORDS-1) word = (uint32_t)cut-1;
            store32(bytes + 4*i, word);
            assert(residue(word, s, reciprocal) == word % s);
            if (word < cut && used < Z) expected[used++] = word % s;
        }
        assert(sample(bytes, s, out) == (k <= 45));
        if (used == Z) assert(memcmp(expected, out, sizeof out) == 0);
    }
    assert(residue(UINT32_MAX, s, reciprocal) == UINT32_MAX % s);
}

static void codecs(void) {
    uint8_t msg[LP_MAX_MESSAGE], got[LP_MAX_MESSAGE], suffix[SUFFIX];
    int32_t lo[Z], z[Z], r[W] = {0}, v[W] = {0};
    uint32_t visits[3];
    unsigned profiles = 0;
    for (unsigned t = 0; t < 256; ++t) {
        uint8_t tag = (uint8_t)t;
        size_t len = lp_bytes(tag);
        if (!len) continue;
        ++profiles;
        assert(len <= sizeof msg);
        int32_t span = width(tag);
        masks((unsigned)span + 2*BETA);
        for (unsigned pattern = 0; pattern < 3; ++pattern) {
            for (size_t i = 0; i < len; ++i)
                msg[i] = (uint8_t)(pattern == 0 ? 0 : pattern == 1 ? 255 : 13*i + 7);
            assert(encode(tag, msg, lo));
            for (unsigned i = 0; i < Z; ++i) z[i] = lo[i] + (i%2 ? span-1 : 0);
            assert(finish_trial(z, lo, span, r, v, suffix, visits));
            assert(decode(tag, suffix, got));
            assert(memcmp(got, msg, len) == 0);
        }
        unsigned k = radix(tag);
        for (unsigned i = 0; i < Z; ++i) z[i] = lo[i] = (int32_t)(k/2-1)*span + 1;
        assert(finish_trial(z, lo, span, r, v, suffix, visits));
        /* The all-maximal digit word fits exactly for power-of-two bases. */
        assert(decode(tag, suffix, got) == ((k & (k-1)) == 0));
        memset(suffix, 0, sizeof suffix);
        put_field(suffix, 0, Z_BITS, GAMMA1); /* z[0] = 0 */
        assert(!decode(tag, suffix, got));
        memset(suffix, 0, sizeof suffix); /* z[0] = GAMMA1 */
        assert(!decode(tag, suffix, got));
    }
    assert(profiles == 33 && !lp_bytes(4) && !lp_bytes(0));
}

/* Evaluate every monomial at each bit-reversed odd root independently
 * of the butterfly schedule. Also check X^i X^j in Z_q[X]/(X^256+1)
 * on all pairs. No signer key is used here. */
static void transform_basis(void) {
    poly r, basis[N], points, expected;
    roots(&r);
    uint64_t power = 1753;
    for (unsigned j = 0; j < N; ++j) {
        unsigned pos = 0;
        for (unsigned bit = 1; bit < N; bit *= 2)
            pos = 2*pos + ((j & bit) != 0);
        points.x[pos] = (uint32_t)power;
        expected.x[pos] = 1;
        power = power * 1753 % Q * 1753 % Q;
    }
    for (unsigned i = 0; i < N; ++i) {
        poly unit = {{0}};
        unit.x[i] = 1;
        basis[i] = unit;
        ntt(&basis[i], &r);
        assert(memcmp(basis[i].x, expected.x, sizeof expected.x) == 0);
        poly back = expected;
        inverse(&back, &r);
        assert(memcmp(back.x, unit.x, sizeof unit.x) == 0);
        for (unsigned j = 0; j < N; ++j)
            expected.x[j] = (uint32_t)((uint64_t)expected.x[j] * points.x[j] % Q);
    }
    for (unsigned i = 0; i < N; ++i) {
        for (unsigned j = 0; j < N; ++j) {
            poly got, direct = {{0}};
            direct.x[(i+j)%N] = i+j < N ? 1 : Q-1;
            product(&got, &basis[i], &basis[j], &r);
            assert(memcmp(got.x, direct.x, sizeof direct.x) == 0);
        }
    }
    for (int32_t x = -Q; x < 2*Q; ++x) {
        uint32_t a = (uint32_t)((x + Q) % Q);
        assert(reduce(x) == a);
        assert(center(a) == (int32_t)((a + Q/2) % Q) - Q/2);
    }
}

static void challenges(void) {
    uint8_t bytes[CHALLENGE_BYTES];
    poly c, expected, a, b, root;
    roots(&root);
    for (unsigned i = 0; i < N; ++i) a.x[i] = (i*32749u) % Q;
    b = a;
    ntt(&b, &root);
    inverse(&b, &root);
    assert(memcmp(a.x, b.x, sizeof a.x) == 0);
    for (unsigned trial = 0; trial < 80; ++trial) {
        memset(&expected, 0, sizeof expected);
        for (unsigned i = 0; i < sizeof bytes; ++i)
            bytes[i] = (uint8_t)(trial < 2 ? 255u*trial : i*(trial+1) + trial*31);
        if (trial == 2) {
            memset(bytes, 255, sizeof bytes);
            for (unsigned j = 0; j < TAU; ++j)
                bytes[sizeof bytes - TAU + j] = (uint8_t)(N-TAU+j);
        }
        unsigned used = 0;
        for (unsigned i = 8; used < TAU && i < sizeof bytes; ++i) {
            unsigned j = bytes[i], pos = N-TAU+used;
            if (j > pos) continue;
            expected.x[pos] = expected.x[j];
            expected.x[j] = ((bytes[used/8] >> (used%8)) & 1u) ? Q-1 : 1;
            ++used;
        }
        assert(challenge(bytes, &c) == (used == TAU));
        assert(memcmp(c.x, expected.x, sizeof c.x) == 0);
    }
}

static void end_to_end(void) {
    uint8_t pk[LP_PUBLIC], wrong[LP_PUBLIC], sig[LP_SIGNATURE], msg[413], out[413];
    memset(msg, 0x53, sizeof msg);
    assert(lp_new(0, pk, LP_PUBLIC) == NULL);
    zeroes(pk, sizeof pk);
    lp_signer *key = lp_new(24000, pk, LP_PUBLIC);
    lp_signer *other = lp_new(1, wrong, LP_PUBLIC);
    assert(key && other);
    lp_free(other);
    assert(lp_sign(key, 1, msg, lp_bytes(1)-1, 1, sig, sizeof sig) == LP_INVALID);
    assert(lp_sign(key, 4, msg, lp_bytes(1), 1, sig, sizeof sig) == LP_INVALID);
    assert(lp_sign(key, 1, msg, lp_bytes(1), 0, sig, sizeof sig) == LP_EXHAUSTED);
    assert(lp_sign(key, 1, msg, lp_bytes(1), 1, sig, sizeof sig-1) == LP_INVALID);
    assert(draws == 0 && key->left == 24000);
    const uint8_t tags[] = {1, 2, 6, 1, 2, 6};
    for (unsigned j = 0; j < sizeof tags; ++j) {
        uint8_t tag = tags[j], alt = tag == 1 ? 2 : 1;
        size_t len = lp_bytes(tag);
        msg[0] = (uint8_t)j;
        assert(lp_sign(key, tag, msg, len, 4000, sig, sizeof sig) == LP_OK);
        assert(key->left + draws == 24000);
        assert(lp_recover(pk, sizeof pk, tag, sig, sizeof sig, out, len) == LP_OK);
        assert(memcmp(out, msg, len) == 0);
        assert(lp_recover(wrong, sizeof wrong, tag, sig, sizeof sig, out, len) != LP_OK);
        zeroes(out, len);
        assert(lp_recover(pk, sizeof pk-1, tag, sig, sizeof sig, out, len) == LP_INVALID);
        assert(lp_recover(pk, sizeof pk, tag, sig, sizeof sig-1, out, len) == LP_INVALID);
        assert(lp_recover(pk, sizeof pk, alt, sig, sizeof sig, out, lp_bytes(alt)) != LP_OK);
        assert(lp_recover(pk, sizeof pk, 4, sig, sizeof sig, out, len) == LP_INVALID);
        assert(lp_recover(pk, sizeof pk, tag, sig, sizeof sig, out, len-1) == LP_INVALID);
        const unsigned positions[] = {0, SEED-1, SEED, SEED+Z_BYTES-1, SEED+Z_BYTES, LP_SIGNATURE-1};
        for (unsigned i = 0; i < sizeof positions/sizeof positions[0]; ++i) {
            sig[positions[i]] ^= 1;
            memset(out, 0xa5, len);
            assert(lp_recover(pk, sizeof pk, tag, sig, sizeof sig, out, len) != LP_OK);
            zeroes(out, len);
            sig[positions[i]] ^= 1;
        }
    }
    lp_free(key);
    /* Cap a long request by both budgets, then check there is no new draw. */
    uint8_t stress[LP_MAX_MESSAGE] = {0};
    key = lp_new(3, pk, LP_PUBLIC);
    assert(key);
    draws = 0;
    assert(lp_sign(key, 255, stress, sizeof stress, 1, sig, sizeof sig) == LP_EXHAUSTED);
    assert(draws == 1 && key->left == 2);
    assert(lp_sign(key, 255, stress, sizeof stress, UINT64_MAX, sig, sizeof sig) == LP_EXHAUSTED);
    assert(lp_sign(key, 1, msg, lp_bytes(1), 500, sig, sizeof sig) == LP_EXHAUSTED);
    assert(draws == 3 && !key->left);
    zeroes(sig, sizeof sig);
    lp_free(key);
    for (int mode = 1; mode <= 3; ++mode) {
        key = lp_new(4096, pk, LP_PUBLIC);
        assert(key);
        rng_mode = mode;
        if (mode == 3) key->pk[0] ^= 1; /* Require final self-verification. */
        memset(sig, 0x55, sizeof sig);
        assert(lp_sign(key, 1, msg, lp_bytes(1), 4096, sig, sizeof sig) == LP_ERROR);
        zeroes(sig, sizeof sig);
        assert(!key->left);
        assert(lp_sign(key, 1, msg, lp_bytes(1), 1, sig, sizeof sig) == LP_EXHAUSTED);
        lp_free(key);
    }
    rng_mode = 0;
}

/* Differential fixture. Use one hard-coded, publicly known seed and
 * deterministic words. The trace mode prints SHA-256 checksums only. */
static void fixture(lp_signer *key) {
    uint8_t seed[32], raw[SK];
    for (unsigned i = 0; i < sizeof seed; ++i) seed[i] = (uint8_t)i;
    OSSL_PARAM params[] = {
        OSSL_PARAM_octet_string(OSSL_PKEY_PARAM_ML_DSA_SEED, seed, sizeof seed),
        OSSL_PARAM_END
    };
    EVP_PKEY_CTX *ctx = EVP_PKEY_CTX_new_from_name(NULL, LP_ALGORITHM, NULL);
    EVP_PKEY *pair = NULL;
    assert(ctx && EVP_PKEY_fromdata_init(ctx) == 1);
    assert(EVP_PKEY_fromdata(ctx, &pair, EVP_PKEY_KEYPAIR, params) == 1);
    size_t n = SK, m = LP_PUBLIC;
    assert(EVP_PKEY_get_raw_private_key(pair, raw, &n) == 1 && n == SK);
    assert(EVP_PKEY_get_raw_public_key(pair, key->pk, &m) == 1 && m == LP_PUBLIC);
    EVP_PKEY_free(pair);
    EVP_PKEY_CTX_free(ctx);
    const unsigned at[] = {0, 64, 128, T0_OFFSET};
    for (unsigned j = 0; j < sizeof at/sizeof at[0]; ++j) {
        raw[at[j]] ^= 1;
        assert(!expand_key(key, raw));
        raw[at[j]] ^= 1;
    }
    assert(expand_key(key, raw));
    OPENSSL_cleanse(raw, sizeof raw);
}

/* Exercise the actual retry, recovery, compare and release path with a
 * disposable public fixture. The two test draws never leave this function. */
static void publication_gate(int receipts) {
    const uint8_t tag = 1;
    const size_t len = lp_bytes(tag);
    uint8_t msg[LP_MAX_MESSAGE], invalid[MASK_BYTES], valid[MASK_BYTES];
    uint8_t expected[LP_SIGNATURE], signature[LP_SIGNATURE];
    lp_signer *key = OPENSSL_zalloc(sizeof *key);
    work *w = OPENSSL_zalloc(sizeof *w);
    assert(key && w);
    fixture(key);
    for (size_t j = 0; j < len; ++j) msg[j] = (uint8_t)(13*j+7);
    memcpy(w->prefix, key->tr, 64);
    frame(w->prefix+66, tag, msg, len);
    assert(encode(tag, msg, w->lo));
    assert(xof(EVP_shake256(), w->prefix, 66+HEAD+len, w->hash, 64));
    int hit = 0, retry = 0;
    for (unsigned i = 0; i < 4096 && !(hit && retry); ++i) {
        uint8_t block[5] = {tag};
        store32(block+1, i);
        assert(xof(EVP_shake256(), block, sizeof block, w->trial.random, MASK_BYTES));
        int code = attempt(key, width(tag), w);
        assert(code == LP_INVALID || code == LP_OK);
        if (code == LP_OK) {
            hit = 1;
            memcpy(valid, w->trial.random, MASK_BYTES);
            memcpy(expected, w->trial.sig, LP_SIGNATURE);
        } else {
            retry = 1;
            memcpy(invalid, w->trial.random, MASK_BYTES);
            zeroes(w->trial.sig+SEED, SUFFIX);
        }
        OPENSSL_cleanse(&w->trial, sizeof w->trial);
    }
    assert(hit && retry);
    OPENSSL_clear_free(w, sizeof *w);
    if (receipts) {
        /* Only this fixture's public key and verified signature go to Lean.
         * No mask or raw key ever crosses the process boundary. */
        assert(fwrite(key->pk, 1, LP_PUBLIC, stdout) == LP_PUBLIC);
        assert(fwrite(expected, 1, LP_SIGNATURE, stdout) == LP_SIGNATURE);
    }
    lp_free(key);

    const int answers[] = {1, 0, -1, 2};
    const unsigned counts[] = {0, 1, 3};
    for (size_t i = 0; i < sizeof counts/sizeof counts[0]; ++i) {
        const size_t normal = sizeof answers/sizeof answers[0];
        for (size_t j = 0; j < normal + (receipts ? KEY_LIMIT : 0); ++j) {
            key = OPENSSL_zalloc(sizeof *key);
            assert(key);
            fixture(key);
            fault = j < normal ? NORMAL : (enum failure)(j-normal+1);
            key->left = fault == KEY_LIMIT ? counts[i] : 8;
            uint64_t cap = fault == CAP_LIMIT ? counts[i] : 6;
            retry_count = counts[i];
            public_retry = invalid;
            public_hit = valid;
            public_size = MASK_BYTES;
            reported = j < normal ? answers[j] : 1;
            public_draws = replies = event_count = 0;
            work_events[0] = 0;
            memset(signature, 0xa5, sizeof signature);
            int status = lp_sign(key, tag, msg, len, cap, signature, sizeof signature);
            assert(!workspace);
            if (event_count) assert(workspace_size == sizeof(work) && work_events[event_count-1] == 'F');
            if (receipts) {
                printf("%u %d %d %d %u %" PRIu64 " %u %s\n", retry_count, (int)fault, reported,
                       status, public_draws, key->left, replies, event_count ? work_events : "-");
            }
            int exhausted = fault == CAP_LIMIT || fault == KEY_LIMIT;
            unsigned charged = fault == ALLOCATION || fault == DIGEST ? 0 :
                               retry_count + (exhausted ? 0u : 1u);
            assert(public_draws == charged && replies == (unsigned)(fault == NORMAL));
            if (exhausted) {
                assert(status == LP_EXHAUSTED && key->left == (fault == CAP_LIMIT ? 8-charged : 0));
                zeroes(signature, LP_SIGNATURE);
            } else if (fault == NORMAL && reported == 1) {
                assert(status == LP_OK && key->left == 8-public_draws);
                assert(memcmp(signature, expected, LP_SIGNATURE) == 0);
            } else {
                assert(status == LP_ERROR && !key->left);
                zeroes(signature, LP_SIGNATURE);
                unsigned before = event_count;
                assert(lp_sign(key, tag, msg, len, 6, signature, sizeof signature) == LP_EXHAUSTED);
                assert(before == event_count);
                assert(public_draws == charged && replies == (unsigned)(fault == NORMAL));
                zeroes(signature, LP_SIGNATURE);
            }
            public_hit = public_retry = NULL;
            fault = NORMAL;
            lp_free(key);
        }
    }
}

static void trace_word(EVP_MD_CTX *h, uint32_t word) {
    uint8_t x[4];
    store32(x, word);
    assert(EVP_DigestUpdate(h, x, sizeof x) == 1);
}

static void vectors(int packets) {
    lp_signer *key = OPENSSL_zalloc(sizeof *key);
    work *w = OPENSSL_zalloc(sizeof *w);
    assert(key && w);
    fixture(key);
    uint8_t msg[LP_MAX_MESSAGE], got[LP_MAX_MESSAGE];
    for (size_t i = 0; i < sizeof msg; ++i) msg[i] = (uint8_t)(13*i+7);
    for (unsigned t = 0; t < 256; ++t) {
        uint8_t tag = (uint8_t)t;
        size_t len = lp_bytes(tag);
        if (!len) continue;
        memcpy(w->prefix, key->tr, 64);
        frame(w->prefix + 66, tag, msg, len);
        assert(encode(tag, msg, w->lo));
        assert(xof(EVP_shake256(), w->prefix, 66+HEAD+len, w->hash, 64));
        for (unsigned i = 0; i < 4096; ++i) {
#if LP_ML_DSA == 44
            /* Two known successes for the larger deterministic profiles. */
            unsigned index = i == 1 && tag == 8 ? 290 : i == 1 && tag == 10 ? 1039 : i;
#else
            /* Include a preselected successful 640-byte fixture. */
            unsigned index = tag == 16 && i == 1 ? 2081 : i;
#endif
            uint8_t block[5] = {tag};
            store32(block+1, index);
            assert(xof(EVP_shake256(), block, sizeof block, w->trial.random, MASK_BYTES));
            int accepted = attempt(key, width(tag), w);
            assert(accepted == 0 || accepted == 1);
            assert(w->trial.visits[0] == Z && w->trial.visits[1] == W &&
                   w->trial.visits[2] == W*OMEGA);
            if (accepted) {
                assert(lp_recover(key->pk, LP_PUBLIC, tag, w->trial.sig, LP_SIGNATURE,
                                  got, len) == LP_OK);
                assert(memcmp(got, msg, len) == 0);
            } else zeroes(w->trial.sig + SEED, LP_SIGNATURE - SEED);
#if LP_ML_DSA == 44
            int last = tag > 10 || accepted;
#else
            int last = tag > 6 ? (tag != 16 || i == 1) : (accepted && i > 0);
#endif
            if (packets) {
                /* Only public-fixture packets that passed lp_recover. */
                if (accepted) {
                    assert(putchar(tag) != EOF);
                    assert(fwrite(w->trial.sig, 1, LP_SIGNATURE, stdout) == LP_SIGNATURE);
                }
                if (last) break;
                continue;
            }
            uint8_t digest[32];
            unsigned bytes = 0;
            EVP_MD_CTX *h = EVP_MD_CTX_new();
            assert(h && EVP_DigestInit_ex(h, EVP_sha256(), NULL) == 1);
            assert(EVP_DigestUpdate(h, key->pk, LP_PUBLIC) == 1);
            assert(EVP_DigestUpdate(h, w->hash, sizeof w->hash) == 1);
            for (unsigned j = 0; j < Z; ++j) trace_word(h, (uint32_t)w->lo[j]);
            for (unsigned j = 0; j < Z; ++j) trace_word(h, w->trial.offsets[j]);
            for (unsigned j = 0; j < Z; ++j) trace_word(h, (uint32_t)w->trial.z[j]);
            for (unsigned j = 0; j < W; ++j) trace_word(h, w->trial.w[j/N].x[j%N]);
            for (unsigned j = 0; j < W; ++j) trace_word(h, (uint32_t)w->trial.r[j]);
            for (unsigned j = 0; j < W; ++j) trace_word(h, (uint32_t)w->trial.v[j]);
            assert(EVP_DigestUpdate(h, w->trial.sig, LP_SIGNATURE) == 1);
            assert(EVP_DigestFinal_ex(h, digest, &bytes) == 1 && bytes == 32);
            EVP_MD_CTX_free(h);
            printf("%u %zu %u %d ", t, len, index, accepted);
            for (unsigned j = 0; j < bytes; ++j) printf("%02x", digest[j]);
            puts("");
            if (last) break;
        }
    }
    OPENSSL_clear_free(w, sizeof *w);
    lp_free(key);
}

int main(int argc, char **argv) {
    if (argc == 2 && (strcmp(argv[1], "vectors") == 0 || strcmp(argv[1], "packets") == 0)) {
        vectors(strcmp(argv[1], "packets") == 0);
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "receipts") == 0) {
        publication_gate(1);
        return 0;
    }
    assert(argc == 1);
    codecs();
    transform_basis();
    challenges();
    publication_gate(0);
    end_to_end();
    puts("33 codecs, 256 bases, 65536 products, fixed samplers, key budgets, public verification and failure paths passed.");
    return 0;
}
