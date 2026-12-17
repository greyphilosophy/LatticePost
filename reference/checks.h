/* Shared by the integer signer and the synthetic coefficient tests. */
#ifndef LP_LINK
#define LP_LINK static
#endif
#include <stdint.h>

#include "params.h"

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
    return ((x + GAMMA - 1u) / ALPHA) % HIGH_DIGITS;
}

/* Append a value to a zeroed bit string, least significant bit first.
 * For the supported 4, 6, 18 and 20-bit fields, skip+bits <= 24.
 * Only public field positions and widths determine the bytes touched. */
static void put_field(uint8_t *out, unsigned i, unsigned bits, uint32_t value) {
    unsigned offset = i*bits, skip = offset & 7u;
    uint32_t x = (value & ((1u << bits)-1u)) << skip;
    out += offset/8;
    out[0] |= (uint8_t)x;
    if (skip + bits > 8) out[1] |= (uint8_t)(x >> 8);
    if (skip + bits > 16) out[2] |= (uint8_t)(x >> 16);
}

/* z = y + cs1, r = canonical(Ay) - cs2, v = centered(ct0).
 * Check both strict residual bounds even when the first checks fail.
 * The suffix holds the packed response and hints without the seed. */
LP_LINK uint32_t finish_trial(const int32_t z[Z], const int32_t lo[Z], int32_t width,
                      const int32_t r[W], const int32_t v[W],
                      uint8_t out[SUFFIX], uint32_t visits[3]) {
    uint32_t bad = 0, weight = 0;
    visits[0] = visits[1] = visits[2] = 0;
    for (unsigned i = 0; i < SUFFIX; ++i) out[i] = 0;
    for (unsigned i = 0; i < Z; ++i) {
        ++visits[0];
        bad |= (uint32_t)(z[i] - lo[i]) >= (uint32_t)width;
        bad |= (uint32_t)(z[i] + MAX_Z) > 2u*MAX_Z;
        /* A rejected coefficient may not fit. Discard the entire suffix below. */
        put_field(out, i, Z_BITS, (uint32_t)(GAMMA1 - z[i]));
    }
    for (unsigned i = 0; i < W; ++i) {
        ++visits[1];
        uint32_t a = reduce(r[i]);
        uint32_t hi = high(a);
        int32_t low = (int32_t)a - (int32_t)(hi * ALPHA);
        low -= (low > Q / 2) * Q;
        bad |= (uint32_t)(low + GAMMA - BETA - 1) >= 2u * (GAMMA - BETA) - 1u;
        bad |= (uint32_t)(v[i] + GAMMA - 1) >= 2u * GAMMA - 1u;
        uint32_t hint = high(reduce((int32_t)a + v[i])) != hi;
        /* Scan the whole list instead of writing at the private weight. */
        for (unsigned j = 0; j < OMEGA; ++j) {
            ++visits[2];
            uint32_t take = hint & (uint32_t)(weight == j);
            out[Z_BYTES+j] |= (uint8_t)(i & (0u - take));
        }
        weight += hint;
        bad |= weight > OMEGA;
        out[Z_BYTES+OMEGA+i/N] = (uint8_t)weight;
    }
    uint32_t ok = (bad == 0);
    for (unsigned i = 0; i < SUFFIX; ++i) out[i] &= (uint8_t)(0u - ok);
    return ok;
}
