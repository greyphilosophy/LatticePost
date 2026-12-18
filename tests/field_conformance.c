/* Exact-size storage, all field values, every alignment in an eight-field
 * block. The expected window comes from a bit-at-a-time encoder. No keys. */
#include "../reference/latticepost.c"
#include <stdio.h>
#include <stdlib.h>

static int fields(unsigned bits, unsigned long long *total) {
    const unsigned size = bits; /* eight fields */
    uint8_t expected[20];
    uint8_t *actual = malloc(size);
    if (!actual) return 0;
    for (unsigned i = 0; i < 8; ++i) {
        const unsigned start = i*bits;
        for (uint32_t v = 0; v < (1u << bits); ++v) {
            memset(actual, 255, size);
            memset(expected, 255, size);
            for (unsigned k = 0; k < bits; ++k) {
                unsigned offset = start+k, byte = offset/8;
                uint8_t bit = (uint8_t)(1u << (offset%8));
                actual[byte] &= (uint8_t)~bit;
                if (!((v >> k)&1u)) expected[byte] &= (uint8_t)~bit;
            }
            put_field(actual, i, bits, v);
            if (memcmp(actual, expected, size) || field(expected, i, bits) != v ||
                field(actual, i, bits) != v) {
                free(actual);
                return 0;
            }
            ++*total;
        }
    }
    free(actual);
    return 1;
}

int main(void) {
    static const unsigned widths[] = {3, 4, 6, 10, 13, 18, 20};
    unsigned long long total = 0;
    for (size_t i = 0; i < sizeof widths/sizeof widths[0]; ++i)
        if (!fields(widths[i], &total)) return 1;
    printf("Mode %d passed %llu field round trips at seven widths and eight positions.\n",
           LP_ML_DSA, total);
    return 0;
}
