# From a random byte buffer to a candidate

[PolyBytes](../proofs/PolyBytes.lean) compares a single modeled signing
attempt with the existing [mode 44](../proofs/Machine44.lean) and
[mode 65](../proofs/Packed65.lean) trial specifications. The comparison
covers every supported profile, every payload of its prescribed length
and every random buffer of the required size.

| Quantity | Mode 44 | Mode 65 |
| --- | ---: | ---: |
| Matrix rows × columns | 4 × 4 | 6 × 5 |
| Input random bytes | 4,276 | 5,300 |
| Signed response coefficients | 1,024 | 1,280 |
| Coefficients in each residual array | 1,024 | 1,536 |
| Packed commitment bytes after the digest | 768 | 768 |
| Seed bytes | 32 | 48 |
| Suffix bytes | 2,388 | 3,261 |

## What the two results require

**Trial agreement.** `bytes44Eq` and `bytes65Eq` take an expanded matrix,
the two secret vectors with their required bounds, a public key byte
list and a common hash source. The unrounded relation used to derive
the low key polynomial must agree with the matrix and secret vectors.
[PolyAttempt](../proofs/PolyAttempt.lean) specifies the observations.

- A short mask or challenge sample gives no candidate. C may still do
  work on discarded buffers. The comparison ignores their contents.
- An ordinary rejection gives a false status and an all-zero suffix.
  The comparison omits the internal seed on rejection.
- Success gives a true status and exactly the serialized signature,
  including the seed.

**Recovery before verification.** In [PolyRecovery](../proofs/PolyRecovery.lean),
`candidate44` and `candidate65` start with the same byte-buffer computations
and assume they return a successful candidate. Here the unrounded
relation can be arbitrary. The public key must have the prescribed
length. The [recovery guarantee](../proofs/RecoveryRelease.lean) identifies
the signature size, the original message and frame in the verification
request, and the public decoding decisions. Publication also requires
a ready provider and a successful verification reply. These theorems
do not imply a provider will accept a given key and candidate.

## How the calculation is checked

1. The [translator](../tests/source_poly.py) checks the pinned C sources,
   both Clang loop shapes and the relevant types. It emits the
   [integer expressions](../proofs/PolySource.lean) for bit reversal,
   power updates, butterfly pairs, scaling, sums, indices and signing
   coefficients. [PolyWords](../proofs/PolyWords.lean) relates the
   unsigned operations to the field modulo 8,380,417.
2. [PolyRoots](../proofs/PolyRoots.lean) proves the state of the root
   table after each store. [PolySchedule](../proofs/PolySchedule.lean)
   checks the eight widths, cursor progression, block order and both
   addresses of every pair. [PolyStage](../proofs/PolyStage.lean) proves
   the in-place array invariant. After processing `k` pairs, entries
   with pair number below `k` have their stage result. All other entries
   retain their previous value. Thus neither input of the next pair has
   been overwritten.
3. [PolyTransform](../proofs/PolyTransform.lean) composes the stages and
   final scaling with the mathematical [forward](../proofs/ForwardNTT.lean)
   and [inverse](../proofs/InverseNTT.lean) transforms. The round trip
   holds for every canonical polynomial. [PolyProducts](../proofs/PolyProducts.lean)
   connects the left-to-right C accumulator to the right-associated
   mathematical sums.
4. [PolyRows](../proofs/PolyRows.lean) supplies the reduced masks and matrix
   rows. [PolyCommit](../proofs/PolyCommit.lean) packs the high fields
   after the 64-byte digest and obtains the same seed for a common
   successful hash source. The challenge comes from the earlier
   [fixed array scan](../proofs/BallArray.lean).
5. [PolyCoefficients](../proofs/PolyCoefficients.lean) derives the response
   `z`, raw residual `r` and adjustment `v`. [PolyFinish](../proofs/PolyFinish.lean)
   proves the [finishing contract](hints.md) from the profile, payload and
   sampled offsets. Its separate comparison with the mathematical signing
   checks uses a coherent relation and distinct challenge positions.
   [PolyBytes](../proofs/PolyBytes.lean) connects the
   [byte sampler](../proofs/SourceSample.lean) and payload encoding to the
   complete trial result.

## Access order

[PolyAccess](../proofs/PolyAccess.lean) instruments the in-place stages.
It loads a root once at the start of each block, reuses it for later
pairs and proves that the result equals the uncached array model. The
ordered sequence of indices, array identities and read or write operations
is identical for any two inputs in the same direction.

Each direction has 255 root loads and 1,024 pairs with two reads and two
writes each. The forward trace has 4,351 events. The inverse trace adds
the specified sequential read and write for each of 256 scaled outputs,
for 4,863 events. This count excludes root generation, local variables,
other signing work and provider calls. The [wider trace model](flow.md)
has additional conditions on public decisions, including retry outcomes.
Instruction timing, physical leakage and compiler transformations remain
outside these results.

## C evidence and remaining work

The [WP contracts](latticepost.c.acsl) check C bounds and selected value
properties, including the accumulator ranges, pointwise products before
inversion and the changed and untouched portions of the final scaling
loop. The [coverage table](coverage.md) counts those obligations.
Transform equivalence is proved in Lean for the separately interpreted
loops. The Clang translator, C-to-loop mapping, storage separation and
correspondence between the two proof systems still require review.

The next integration step is to connect raw key expansion and its stored
transformed arrays to the expanded inputs used here. The hash source
models successful calls. Concrete random generation, provider failures,
cleanup and the complete retrying C caller still need a single refinement
argument. The reference code and its public API are unchanged.

## Reproduce

Run the [verification commands](README.md#reproduce). The regeneration
check is `python3 tests/source_poly.py`. The `--wire` suite runs
[the comparison](../tests/poly_path.py) on zero, dense, boundary and
nonempty-hint inputs for each mode. These are public synthetic arrays.

The [C harness](../tests/poly_path.c) runs the actual `attempt` routine.
Python evaluates and interpolates at all 256 points directly, computes
the signed products by schoolbook multiplication modulo `X^256 + 1`,
and derives the SHAKE seed and challenge. [Lean](../tests/PolyCases.lean)
takes that challenge as input and uses [eager arrays](../proofs/PolyArrays.lean)
proved to have the same values as the transform functions. All three
paths compare roots, transforms, products, mask and challenge spectra,
rows, `z`, `r`, `v`, status, suffix and packed commitment. The C seed is
also compared with Python. These examples complement the universal
statements and leave the source mapping in the review boundary.
