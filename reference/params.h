/* Internal ML-DSA layouts, from FIPS 204 tables 1 and 2. */
#ifndef LATTICEPOST_PARAMS_H
#define LATTICEPOST_PARAMS_H
#include "latticepost.h"

#if LP_ML_DSA == 44
#define LP_ALGORITHM "ML-DSA-44"
#define LP_VERSION "v1.0"
enum { L = 4, K = 4, SEED = 32, TAU = 39, ETA = 2, SHORT_BITS = 3,
       Z_BITS = 18, HIGH_BITS = 6, HIGH_DIGITS = 44, OMEGA = 80 };
#else
#define LP_ALGORITHM "ML-DSA-65"
#define LP_VERSION "v1"
enum { L = 5, K = 6, SEED = 48, TAU = 49, ETA = 4, SHORT_BITS = 4,
       Z_BITS = 20, HIGH_BITS = 4, HIGH_DIGITS = 16, OMEGA = 55 };
#endif
enum { Q = 8380417, N = 256, Z = L*N, W = K*N, BETA = TAU*ETA,
       ALPHA = (Q-1)/HIGH_DIGITS, GAMMA = ALPHA/2,
       GAMMA1 = 1 << (Z_BITS-1), MAX_Z = GAMMA1-BETA-1,
       T0_OFFSET = 128 + (Z+W)*SHORT_BITS/8, SK = T0_OFFSET + W*13/8,
       HIGH_BYTES = W*HIGH_BITS/8, Z_BYTES = Z*Z_BITS/8,
       SUFFIX = Z_BYTES + OMEGA + K };
_Static_assert(LP_PUBLIC == 32 + W*10/8, "public key length");
_Static_assert(LP_SIGNATURE == SEED + SUFFIX, "signature length");
_Static_assert(HIGH_BYTES == 768, "commitment length");
#endif
