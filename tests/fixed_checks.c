/*
 * Research test for the checks after the polynomial products.
 * No keys, hash, mask generation or signing entry point. Synthetic data only.
 * Inputs are bounded as below. Never call this on untrusted integers.
 * A fixed traversal in C does not guarantee constant-time machine code.
 */
#include <stdint.h>

enum { Q = 8380417, GAMMA = 261888, ALPHA = 523776, BETA = 196 };

static uint32_t subtract_q(uint32_t a) {
    /* a < 3Q, so unsigned underflow sets bit 31 exactly when a < Q. */
    uint32_t b = a - Q;
    return b + ((0u - (b >> 31)) & Q);
}

static uint32_t reduce(int32_t x) {
    /* -Q <= x < 2Q. */
    return subtract_q(subtract_q((uint32_t)(x + Q)));
}

static uint32_t high(uint32_t x) {
    return ((x + GAMMA - 1u) / ALPHA) & 15u;
}

/*
 * z = y + cs1, abs(z) <= 524483. Lower endpoints and widths are from
 * the interval model. r = canonical(Ay) - cs2, abs(cs2) <= 196.
 * v = centered(ct0), abs(v) <= 49 * 4096. Test the v guard as well
 * on synthetic boundary values up to +/- (GAMMA + 1).
 * out is the 3261-byte response and hint suffix without the challenge.
 */
uint32_t finish_trial(const int32_t z[1280], const int32_t lo[1280], int32_t width,
                      const int32_t r[1536], const int32_t v[1536],
                      uint8_t out[3261], uint32_t visits[3]) {
    uint32_t bad = 0, weight = 0;
    visits[0] = visits[1] = visits[2] = 0;
    for (unsigned i = 0; i < 3261; ++i) out[i] = 0;
    for (unsigned i = 0; i < 1280; ++i) {
        ++visits[0];
        bad |= (uint32_t)(z[i] - lo[i]) >= (uint32_t)width;
        bad |= (uint32_t)(z[i] + 524091) > 1048182u;
        /* A rejected coefficient may not fit. Discard the entire suffix below. */
        uint32_t x = ((uint32_t)(524288 - z[i]) & 0xfffffu) << ((i & 1u) * 4);
        unsigned p = i * 20 / 8;
        out[p] |= (uint8_t)x;
        out[p+1] = (uint8_t)(x >> 8);
        out[p+2] = (uint8_t)(x >> 16);
    }
    for (unsigned i = 0; i < 1536; ++i) {
        ++visits[1];
        uint32_t a = reduce(r[i]);
        uint32_t hi = high(a);
        int32_t low = (int32_t)a - (int32_t)(hi * ALPHA);
        low -= (low > Q / 2) * Q;
        bad |= (uint32_t)(low + GAMMA - BETA - 1) >= 2u * (GAMMA - BETA) - 1u;
        bad |= (uint32_t)(v[i] + GAMMA - 1) >= 2u * GAMMA - 1u;
        uint32_t hint = high(reduce((int32_t)a + v[i])) != hi;
        /* Scan the whole list instead of writing at the private weight. */
        for (unsigned j = 0; j < 55; ++j) {
            ++visits[2];
            uint32_t take = hint & (uint32_t)(weight == j);
            out[3200+j] |= (uint8_t)(i & (0u - take));
        }
        weight += hint;
        bad |= weight > 55u;
        out[3255+i/256] = (uint8_t)weight;
    }
    uint32_t ok = (bad == 0);
    for (unsigned i = 0; i < 3261; ++i) out[i] &= (uint8_t)(0u - ok);
    return ok;
}
