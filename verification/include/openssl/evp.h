/* Opaque provider handles. No provider implementation is linked here. */
#ifndef LP_VERIFY_EVP_H
#define LP_VERIFY_EVP_H
typedef struct env_key EVP_PKEY;
typedef struct env_ctx EVP_MD_CTX;
typedef struct env_md EVP_MD;
EVP_PKEY *EVP_PKEY_new_raw_public_key_ex(void *, const char *, const char *, const unsigned char *, size_t);
EVP_MD_CTX *EVP_MD_CTX_new(void);
void EVP_MD_CTX_free(EVP_MD_CTX *);
void EVP_PKEY_free(EVP_PKEY *);
int EVP_DigestVerifyInit(EVP_MD_CTX *, void *, const EVP_MD *, void *, EVP_PKEY *);
int EVP_DigestVerify(EVP_MD_CTX *, const unsigned char *, size_t, const unsigned char *, size_t);
int EVP_DigestInit_ex(EVP_MD_CTX *, const EVP_MD *, void *);
int EVP_DigestUpdate(EVP_MD_CTX *, const void *, size_t);
int EVP_DigestFinalXOF(EVP_MD_CTX *, unsigned char *, size_t);
const EVP_MD *EVP_shake128(void);
const EVP_MD *EVP_shake256(void);
EVP_PKEY *EVP_PKEY_Q_keygen(void *, const char *, const char *, ...);
int EVP_PKEY_get_raw_public_key(const EVP_PKEY *, unsigned char *, size_t *);
int EVP_PKEY_get_raw_private_key(const EVP_PKEY *, unsigned char *, size_t *);
#endif
