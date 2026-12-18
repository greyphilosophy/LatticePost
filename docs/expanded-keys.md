# Expanded keys and released signatures

The entry points [Import44.release](../proofs/Import44.lean) and
[Import65.release](../proofs/Import65.lean) take an accepted expanded
secret key, its supplied public bytes and a report from the request loop.
For a successful report they give the signature length, recovery of the
original payload, and acceptance by the ordinary verifier with those
public bytes. Mode 65 explicitly reads the rounded public coefficients.
Mode 44 requires agreement on successfully expanded challenges.

| Field | Mode 44 | Mode 65 |
| --- | ---: | ---: |
| Secret input, bytes | 2,560 | 4,032 |
| Public input, bytes | 1,312 | 1,952 |
| Short fields | 2,048 × 3 bits | 2,816 × 4 bits |
| First byte of short block | 128 | 128 |
| First byte of low block | 896 | 1,536 |
| Low fields | 1,024 × 13 bits | 1,536 × 13 bits |
| Public high fields | 1,024 × 10 bits | 1,536 × 10 bits |

Offsets are zero based. The 32-byte seed starts both inputs. The secret
input has a further 32-byte field followed by the 64-byte public-key
digest. The codec preserves the intervening field exactly. The modeled
validation checks leave its value unrestricted, as in `expand_key`.

* [KeyFields](../proofs/KeyFields.lean) uses the conditional loads of
  `Bits.field`. [KeyBlocks](../proofs/KeyBlocks.lean) proves both directions
  of the exact-length block codec, even for inputs that fail validation.
* [KeyRound](../proofs/KeyRound.lean) checks the centered sign convention,
  the high part and the signed low interval from −4,095 to 4,096.
* [KeyValidation.acceptedIff](../proofs/KeyValidation.lean) characterizes
  passing inputs as precisely the encodings of a short witness with the
  corresponding rounded key, seed and digest. The model checks all short
  positions, including the second vector.

The proofs assume the stated matrix and hash source. They describe
consistency of the supplied key material. They do not establish its
origin, secrecy, randomness, provider behavior, or the memory semantics
of C. Recheck with `sh proofs/check.sh` using the pinned toolchain.

## Binding the matrix to the public seed

[Initialized](../proofs/Initialized.lean) takes the first 32 public bytes
and calls the modeled matrix sampler before validation. The two
`verified` theorems now use the same source for setup, signing and
the ordinary verifier. They require successful initialization and a
successful report. They do not assume independent calls to that source.

[MatrixRead](../proofs/MatrixRead.lean) proves that a 1,024-byte buffer
splits into 341 little-endian triples and an unused final byte.
[MatrixLoad](../proofs/MatrixLoad.lean) checks the column-then-row suffix
on the seed, the early stop at 256 accepted entries, and the entry order
used by the matrix products. [SetupBatch](../proofs/SetupBatch.lean) proves
that success requires every polynomial to fill. Its result is independent
of the mathematical padding on both success and failure.

[SetupRead](../proofs/SetupRead.lean) separately checks the low-nibble-first
500-byte prefix used in an ideal short-vector sampling experiment. This
prefix is a modeling choice. The C importer reads the provider's expanded
key and does not impose a 500-byte limit on the provider.
