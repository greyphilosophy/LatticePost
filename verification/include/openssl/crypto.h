/* Verification declarations only. The library is built with OpenSSL. */
#ifndef LP_VERIFY_CRYPTO_H
#define LP_VERIFY_CRYPTO_H
#include <stddef.h>
#include <stdint.h>
/*@ requires \valid(d+(0 .. n-1));
    assigns d[0 .. n-1]; */
void OPENSSL_cleanse(uint8_t *d, size_t n);
/*@ requires \valid_read(a+(0 .. n-1)) && \valid_read(b+(0 .. n-1));
    assigns \nothing;
    ensures \result == 0 ==> (\forall integer i; 0 <= i < n ==> a[i] == b[i]); */
int CRYPTO_memcmp(const uint8_t *a, const uint8_t *b, size_t n);
void OPENSSL_clear_free(void *, size_t);
void *OPENSSL_zalloc(size_t);
void *OPENSSL_malloc(size_t);
#endif
