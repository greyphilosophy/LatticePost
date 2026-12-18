/* Opaque provider handles, disjoint from all application-owned storage.
 * Frames describe effects on application objects only. */
#ifndef LP_VERIFY_EVP_H
#define LP_VERIFY_EVP_H
typedef struct env_key EVP_PKEY;
typedef struct env_ctx EVP_MD_CTX;
typedef struct env_md EVP_MD;

/*@ requires \valid_read(pk+(0 .. n-1));
    assigns \result \from pk[0 .. n-1], n; */
EVP_PKEY *EVP_PKEY_new_raw_public_key_ex(void *, const char *, const char *,
                                        const unsigned char *pk, size_t n);
/*@ assigns \result \from \nothing; */
EVP_MD_CTX *EVP_MD_CTX_new(void);
/*@ assigns \nothing; */
void EVP_MD_CTX_free(EVP_MD_CTX *);
/*@ assigns \nothing; */
void EVP_PKEY_free(EVP_PKEY *);
/*@ requires c != \null && k != \null;
    assigns \nothing; */
int EVP_DigestVerifyInit(EVP_MD_CTX *c, void *, const EVP_MD *, void *, EVP_PKEY *k);
/*@ requires c != \null;
    requires \valid_read(s+(0 .. n-1)) && \valid_read(m+(0 .. len-1));
    assigns \nothing; */
int EVP_DigestVerify(EVP_MD_CTX *c, const unsigned char *s, size_t n,
                     const unsigned char *m, size_t len);
/*@ requires c != \null && md != \null;
    assigns \nothing; */
int EVP_DigestInit_ex(EVP_MD_CTX *c, const EVP_MD *md, void *);
/*@ requires c != \null && \valid_read(m+(0 .. len-1));
    assigns \nothing; */
int EVP_DigestUpdate(EVP_MD_CTX *c, const unsigned char *m, size_t len);
/*@ requires c != \null && \valid(out+(0 .. n-1));
    assigns out[0 .. n-1]; */
int EVP_DigestFinalXOF(EVP_MD_CTX *c, unsigned char *out, size_t n);
/*@ assigns \result \from \nothing; */
const EVP_MD *EVP_shake128(void);
/*@ assigns \result \from \nothing; */
const EVP_MD *EVP_shake256(void);
/*@ assigns \result \from \nothing; */
EVP_PKEY *EVP_PKEY_Q_keygen(void *, const char *, const char *, ...);
/*@ requires k != \null && \valid(n) && \valid(out+(0 .. *n-1));
    requires \separated(n,out+(0 .. *n-1));
    assigns *n, out[0 .. *n-1]; */
int EVP_PKEY_get_raw_public_key(const EVP_PKEY *k, unsigned char *out, size_t *n);
/*@ requires k != \null && \valid(n) && \valid(out+(0 .. *n-1));
    requires \separated(n,out+(0 .. *n-1));
    assigns *n, out[0 .. *n-1]; */
int EVP_PKEY_get_raw_private_key(const EVP_PKEY *k, unsigned char *out, size_t *n);
#endif
