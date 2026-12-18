/* Public synthetic coefficients. Check the pinned C function directly. */
#define LP_LINK
#include "../reference/checks.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

static int read_vector(int32_t *xs, unsigned n) {
    for (unsigned j = 0; j < n; ++j)
        if (scanf("%" SCNd32, &xs[j]) != 1) return 0;
    return 1;
}

int main(void) {
    int32_t z[Z], lo[Z], r[W], v[W], width;
    uint32_t visits[3];
    uint8_t storage[SUFFIX+2];
    while (scanf("%" SCNd32, &width) == 1) {
        if (!read_vector(lo, Z) || !read_vector(z, Z) ||
            !read_vector(r, W) || !read_vector(v, W)) return 1;
        memset(storage, 0xa5, sizeof storage);
        uint32_t ok = finish_trial(z, lo, width, r, v, storage+1, visits);
        if (visits[0] != Z || visits[1] != W || visits[2] != W*OMEGA ||
            storage[0] != 0xa5 || storage[SUFFIX+1] != 0xa5 || ok > 1) return 2;
        if (putchar((int)ok) == EOF || fwrite(storage+1, 1, SUFFIX, stdout) != SUFFIX)
            return 3;
    }
    return !feof(stdin) || fflush(stdout) != 0;
}
