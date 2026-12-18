/* External contracts, only for Frama-C. Specialize byte operations on
 * complete word arrays and polynomials to keep the Typed memory model. */
#ifndef LP_VERIFICATION_MEMORY
#define LP_VERIFICATION_MEMORY
#include "word_facts.h"
#include "allocation_model.h"

/*@ requires \valid(d+(0 .. n-1));
    requires v == 0;
    assigns d[0 .. n-1];
    ensures \forall integer i; 0 <= i < n ==> d[i] == 0;
*/
void clear_bytes(uint8_t *d, int v, size_t n);

/*@ requires \valid(d+(0 .. Z-1));
    requires v == 0 && n == Z*sizeof(uint32_t);
    assigns d[0 .. Z-1];
    ensures \forall integer i; 0 <= i < Z ==> d[i] == 0;
*/
void clear_words(uint32_t *d, int v, size_t n);

/*@ requires \valid(d);
    requires v == 0 && n == sizeof(poly);
    assigns *d;
    ensures \forall integer i; 0 <= i < N ==> d->x[i] == 0;
*/
void clear_poly(poly *d, int v, size_t n);

/*@ requires \valid(d+(0 .. n-1));
    requires \valid_read(s+(0 .. n-1));
    requires \separated(d+(0 .. n-1),s+(0 .. n-1));
    assigns d[0 .. n-1];
    ensures \forall integer i; 0 <= i < n ==> d[i] == s[i];
*/
void copy_bytes(uint8_t *d, const uint8_t *s, size_t n);

#undef memset
#define memset clear_bytes
#undef memcpy
#define memcpy copy_bytes
#endif
