/* Public synthetic inputs only. Exercise the pinned static writer at the
 * production offsets, including already occupied bytes and high input bits. */
#define LP_LINK
#include <stdio.h>
#include <string.h>
#ifdef RECORD_WRITES
#include <stdint.h>

static FILE *records;
static uint8_t *origin;

static void observed_or(uint8_t *p, uint8_t mask) {
    size_t pos = (size_t)(p - origin);
    uint8_t old = *p;
    *p = (uint8_t)(old | mask);
    uint8_t pair[] = {1, (uint8_t)pos, (uint8_t)(pos >> 8), old,
                      2, (uint8_t)pos, (uint8_t)(pos >> 8), *p};
    if (fwrite(pair, 1, sizeof pair, records) != sizeof pair) perror("writer log");
}
#include "observed.h"
#else
#include "../reference/checks.h"
#endif

static uint32_t sample_word(unsigned test, unsigned i) {
    switch (test) {
        case 0: return 0;
        case 1: return UINT32_MAX;
        default: return 0x80000000u | (i*65537u + 37u*i*i + 17u);
    }
}

static void init(uint8_t *out, unsigned len, unsigned base, unsigned size, unsigned test) {
#ifdef RECORD_WRITES
    origin = out;
#endif
    for (unsigned k = 0; k < len; ++k) out[k] = (uint8_t)(1u + (29u*k + 13u) % 255u);
    if (test != 3) memset(out+base, 0, size);
}

int main(void) {
    uint8_t sig[LP_SIGNATURE], hash[64+HIGH_BYTES+8];
#ifdef RECORD_WRITES
    records = fopen("writer.bin", "wb");
    if (!records) return 1;
#endif
    for (unsigned test = 0; test < 4; ++test) {
        init(sig, sizeof sig, SEED, Z_BYTES, test);
        for (unsigned i = 0; i < Z; ++i)
            put_field(sig+SEED, i, Z_BITS, sample_word(test, i));
        init(hash, sizeof hash, 64, HIGH_BYTES, test);
        for (unsigned i = 0; i < K; ++i)
            for (unsigned j = 0; j < N; ++j)
                put_field(hash+64, N*i+j, HIGH_BITS, sample_word(test, N*i+j));
        if (fwrite(sig, 1, sizeof sig, stdout) != sizeof sig ||
            fwrite(hash, 1, sizeof hash, stdout) != sizeof hash) return 1;
    }
#ifdef RECORD_WRITES
    if (ferror(records) || fclose(records)) return 1;
#endif
    return fflush(stdout) != 0;
}
