/* Verification declarations only. The library is built with OpenSSL. */
#ifndef LP_VERIFY_CRYPTO_H
#define LP_VERIFY_CRYPTO_H
#include <stddef.h>
void OPENSSL_cleanse(void *, size_t);
void OPENSSL_clear_free(void *, size_t);
void *OPENSSL_zalloc(size_t);
void *OPENSSL_malloc(size_t);
int CRYPTO_memcmp(const void *, const void *, size_t);
#endif
