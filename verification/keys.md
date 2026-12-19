# From expanded keys to a released signature

The starting inputs are the two byte strings supplied by the key provider.
The [setup theorem](../proofs/KeySetup.lean) determines when the model
installs them. The [release theorem](../proofs/CallerRelease.lean)
identifies the exact draw behind each successful signing call. The
[forward theorem](../proofs/CallerIssue.lean) shows when an eligible
draw will be released. Both directions cover all supported profiles.

| Input or check | Mode 44 | Mode 65 |
| --- | ---: | ---: |
| Expanded private bytes | 2,560 | 4,032 |
| Public bytes | 1,312 | 1,952 |
| Matrix rows × columns | 4 × 4 | 6 × 5 |
| Short coefficients | 2,048 at 3 bits | 2,816 at 4 bits |
| High and low pairs | 1,024 | 1,536 |
| Random bytes per draw | 4,276 | 5,300 |
| Released signature bytes | 2,420 | 3,309 |

## What setup installs

1. [KeyDecode](../proofs/KeyDecode.lean) proves the field reads, including
   packed fields that share bytes, and the row order for both loop nests.
   The raw header holds a 32-byte seed, 32 opaque bytes and a 64-byte
   digest. The middle block has no validation condition in this reference.
2. [KeyMatrix](../proofs/KeyMatrix.lean) requests 1,024 bytes per entry
   from the public seed followed by column and row. It considers at most
   341 complete triples, keeps the first 256 values below the modulus
   after masking, and reports a shortage when there are too few.
3. [KeyCompare](../proofs/KeyCompare.lean) proves that the accumulated
   flag is zero exactly when all checks pass. The two header comparisons
   use equality of their slices. [KeyRows](../proofs/KeyRows.lean)
   recomputes the coefficients of `A s1 + s2`. Both the supplied 10-bit
   high and 13-bit low fields must match.
4. [KeyInstall](../proofs/KeyInstall.lean) proves equality of the
   transformed `s1`, `s2` and `t0` arrays on acceptance. In `setup44Iff`
   and `setup65Iff`, success is equivalent to matrix completion, acceptance
   under the earlier [expanded-key specification](../docs/expanded-keys.md)
   and the stated values of the matrix, digest and three installed arrays.
5. [KeyTrial](../proofs/KeyTrial.lean) uses those arrays and the cached
   digest directly. Its result agrees with the earlier signing trial on
   the same bytes. [KeyJudge](../proofs/KeyJudge.lean) proves recovery
   and strict ordinary verification against the supplied public key.
   Both `strict44` and `strict65` use a filled challenge from the same
   source for every verifier prefix of at least 248 bytes after the eight
   sign bytes. They need no arbitrary fallback challenge.

## Signing with two budgets

[CallerLoop](../proofs/CallerLoop.lean) interprets the extracted guards.
It checks input validity before either budget and tests both budgets
before preparation. The recursive loop decrements both counters before
each random draw. Its receipt agrees with the earlier single-fuel
signer using the minimum of the caller limit and the lifetime allowance.
Receipts record status, number of draws, remaining allowance and output
bytes when a writable output exists.

[CallerGate](../proofs/CallerGate.lean) links one draw to the recovery
wrapper and final comparison. The accepted packet is checked against the
requested message before it can be copied. The following statements use
properly sized inputs for a supported profile and an installed key.

- Apply `Caller.release` to `correct44` or `correct65`. A successful
  receipt identifies a draw within both limits. Every earlier draw was
  an ordinary rejection. The final draw produced precisely the released
  bytes and the provider accepted the intended frame. The strict verifier
  conclusion follows from the trial itself, even with arbitrary provider
  responses.
- Conversely, `issue44` and `issue65` assume successful preparation, a
  complete first candidate within both limits, a ready verifier and
  provider agreement with strict ordinary verification. The candidate
  is then released and the remaining budget is exact. There is no
  eventual-success or distribution premise.
- [CallerFailure](../proofs/CallerFailure.lean) covers preparation
  failure, a failed random draw, either failed attempt hash, sampler
  shortage and refusal during recovery. Fatal exits zero the modeled
  output and retire the key. An ordinary rejection alone can retry.
  With successful preparation, exhaustion means every available draw
  was an ordinary rejection, including the case of zero available draws.

## Observable behavior

[KeyAccess](../proofs/KeyAccess.lean) runs the error accumulator together
with a list of comparison indices. After matrix and digest preparation,
that list is identical for arbitrary decoded values, even on rejection.
It contains 4,096 short, high and low comparisons in mode 44 and 5,888
in mode 65. This count excludes the two header comparisons, matrix
sampling and the final status.

[CallerTrace](../proofs/CallerTrace.lean) compares two prepared calls
with the same public key, message, profile, starting position and budgets.
At charged positions the attempts must agree on the failure stage or
trial classification. Calls reaching recovery must have compatible
provider replies. Under those premises the draw counts, status, remaining
allowance and modeled recovery histories agree. The observation hides
signature contents and retains the lengths, frame, decoder decisions
and provider call order. The signature itself is an explicit output.
Whether retry classifications disclose private information remains open.

## Evidence and limits

The [key translator](../tests/source_key.py) checks the matrix and
expansion bodies. The [caller translator](../tests/source_sign.py)
checks the signing body including cleanup jumps. Both emit selected
expressions for the Lean interpreters. The [WP contracts](README.md)
independently check C bounds and selected effects. The [memory proof](memory.md)
reloads the final modeled arrays from typed chunks and derives the nested
recovery call's buffer obligations from the signer and workspace. The
translation, intermediate stores and concrete provider still require review. Setup assumes successful XOF calls and
the specified comparison semantics. Signing represents external failures
as replies. A shortage gives a fatal outcome even though C can continue
working on scratch arrays before returning. The proof does not identify
each intermediate memory operation on that path.

The [ownership proof](lifetime.md) now checks the constructor and
destructor control paths and the lifetime of temporary buffers.
Outstanding work includes concrete allocator and provider internals,
physical erasure, compiler preservation and timing on a target machine. These results do
not certify whole-program C correctness or hardware constant time.

Run the [reproduction steps](README.md#reproduce). The wire suite includes
two differential checks using public data.

- [Key fixtures](../tests/key_path.py) compare 20 cases with compiled
  C, [Lean](../tests/KeyCases.lean) and a dense evaluation and interpolation
  calculation. Python supplies SHAKE blocks to Lean. C computes its own.
  On acceptance the test checks the root table, matrix, digest and all
  three vectors. Cases include changed opaque bytes, seed and digest
  mismatches and changes at both ends of each packed block.
- [Caller schedules](../tests/caller_path.py) compare 72 executions of
  the compiled public caller and the [Lean control model](../tests/CallerCases.lean).
  These use profile tag 1 and zero, one or three prior rejections.
  The test schedules allocation, digest, random, seed hash, stream hash,
  sampler and budget exits plus four verifier replies. The real verifier
  must accept before the test substitutes a reply. Lean replays the
  scheduled trial results and runs recovery on the public signature.
  The two harnesses check output contents and compare status, draw count,
  remaining allowance and recovery visits. Trial arithmetic has a separate
  [differential check](polynomials.md#reproduce).
