/* Research only. Disposable keys, no persistent secret-key interface.
 * Keep each signer on one thread. Never clone, fork or restore a live key.
 * All buffers must be disjoint. Supply their actual lengths, in bytes.
 * Only LP_OK indicates success. Non-success clears a valid output buffer.
 */
#ifndef LATTICEPOST_H
#define LATTICEPOST_H
#include <stddef.h>
#include <stdint.h>

enum { LP_PUBLIC = 1952, LP_SIGNATURE = 3309, LP_MAX_MESSAGE = 1440 };
enum { LP_OK = 1, LP_INVALID = 0, LP_EXHAUSTED = -1, LP_ERROR = -2 };
typedef struct lp_signer lp_signer;

/* Zero for an unknown tag. The public tag is part of the signed frame. */
size_t lp_bytes(uint8_t tag);

/* Generate a fresh key with a fixed nonzero lifetime trial budget.
 * The caller owns the returned handle. NULL on any failure. */
lp_signer *lp_new(uint64_t budget, uint8_t *public_key, size_t pk_len);
void lp_free(lp_signer *key);

/* A call spends at most limit attempts from the remaining budget.
 * A cryptographic or internal failure disables further use of this key. */
int lp_sign(lp_signer *key, uint8_t tag, const uint8_t *message, size_t len,
            uint64_t limit, uint8_t *signature, size_t sig_len);

/* Supply a trusted raw ML-DSA-65 public key. No output until verified. */
int lp_recover(const uint8_t *public_key, size_t pk_len, uint8_t tag,
               const uint8_t *signature, size_t sig_len,
               uint8_t *message, size_t len);
#endif
