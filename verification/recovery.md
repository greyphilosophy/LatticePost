# Recovery and ordinary verification in modes 44 and 65

The public API returns a message only after checking the **original signature**
against the recovered frame. A caller can read some packets that fail ordinary
verification. The distinction matters when the signer checks its own candidate
before releasing it.

Start with [RecoveryPath.lean](../proofs/RecoveryPath.lean). The proof covers
all 33 profiles in each build. The two public entry points are `lp44_recover`
and `lp_recover`. Their shared C source is [latticepost.c](../reference/latticepost.c).

## What the theorems say

| Entry point | Result | Required assumptions |
| --- | --- | --- |
| [Control.refinement](../proofs/RecoveryControl.lean) | The interpreter of the extracted wrapper returns exactly the modeled status, output, decisions and ordered calls for all its inputs. | The restricted translation and operation meanings below. |
| [success and failure](../proofs/RecoveryCall.lean), `Control.clears` | A successful call needs present buffers, correct sizes, a recognized tag, successful decoding, successful setup and verifier reply 1. Every failed call clears the advertised writable output. A null output has no bytes. | Valid disjoint slices or absent pointers in the model. No assumption of verifier correctness. |
| `complete44`, `complete65` | On a correctly sized call for a profile, success is equivalent to successful setup, recovery in the independent packet specification and strict ordinary verification of the frame. | The provider agrees on acceptance with the chosen Lean judge. |
| `publication44`, `publication65` | Success also gives the exact output and ordered calls, including verification arguments, the output copy and cleanup. | Same conditions as the acceptance equivalences. |
| [recoverReport](../proofs/RecoveryRelease.lean), `issue44`, `issue65` | A sent packet in the finite signer model decodes to the requested bytes. With working setup and verifier agreement, the caller's equality check permits release of that exact signature. | Initialized model key, same source, matching report and sent status. The challenge prefix has at least 248 bytes. |
| `blocked` | If setup fails or verification of that candidate does not return 1, the recovery output and modeled signature output are zero. | The candidate satisfies the recovery guarantee. No verifier agreement is needed. |
| `paired` | Two such candidates have equal observed recovery behavior under the conditions below. | Same mode, profile, public key and intended bytes, plus matching setup and applicable verifier decisions. |

The acceptance equivalences quantify over arbitrary packets of the selected
sizes. They do not assume a packet came from the signer. The signing result
has a separate premise about provenance. It uses
[VerifiedPrefix44](../proofs/VerifiedPrefix44.lean) and
[VerifiedPrefix65](../proofs/VerifiedPrefix65.lean).

## What crosses the boundary

| Mode | Key bytes | Signature bytes | Response offset and length | Coefficients | Frame header |
| --- | ---: | ---: | --- | --- | ---: |
| 44 | 1,312 | 2,420 | 32, then 2,304 bytes | 1,024 × 18 bits | 39 bytes |
| 65 | 1,952 | 3,309 | 48, then 3,200 bytes | 1,280 × 20 bits | 37 bytes |

The header includes the mode-specific label, its terminating zero and the tag.
The only bytes copied to the caller on success are the body after this header.
Mode 65 uses a full signature parse in its packet specification. The decoder
alone reads only the response. [RecoveryVerifier](../proofs/RecoveryVerifier.lean)
obtains the parse from strict acceptance in the forward direction. For mode
44 the conversion preserves the original signature and ordinary verification
checks the remaining fields.

The provider abstraction models key import, context allocation, initialization
and the result of verifying the supplied bytes. A reply of 0 means invalid.
A reply other than 0 or 1 means an internal error. Setup failures also produce
an internal error. The agreement predicates concern acceptance only. They
take a public key, a matrix, a hash source and a finite challenge prefix as
parameters. Real OpenSSL conformance for all packets, including its challenge
expansion behavior, is an assumption. The honest model prefix result alone
cannot establish that assumption for arbitrary input.

## From C to the model

1. [The extractor](../tests/source_recovery.py) checks the exact restricted
   syntax, parameter order, types, bindings, status constants, offsets, sizes
   and label in both Clang trees. It emits the shared arithmetic and two
   [layouts](../proofs/RecoverySource.lean). It translates the wrapper's
   statement order, short-circuit conditions, branches and returns into one
   [control tree](../proofs/RecoveryProgram.lean). The builds must agree
   after mode specialization.
2. [RecoveryLoops](../proofs/RecoveryLoops.lean) checks the unsigned descending
   index, 64-bit ascending index, early return and in-place stores. Each byte
   pass preserves memory outside the updated interval. [RecoveryScan](../proofs/RecoveryScan.lean)
   proves carry arithmetic and rejection, including high carry on the last
   byte. [RecoveryLayout](../proofs/RecoveryLayout.lean) connects the field
   reader, table and width to both packet decoders. [RecoveryExec](../proofs/RecoveryExec.lean)
   proves an equivalent integer implementation for running the tests. It
   preserves each decision on unsuccessful as well as successful paths.
3. [The interpreter](../proofs/RecoveryControl.lean) models disjoint byte
   slices, an internal frame, opaque provider handles and the reply. It
   executes the extracted control tree with the loop model. Its equality to
   [the wrapper specification](../proofs/RecoveryCall.lean) includes the
   arguments at the provider boundary and the order of release and cleanup.
4. The [WP checks](README.md) independently establish selected properties
   on the annotated C bodies. These include frame preservation, complete
   output clearing, the original signature at verification, the copy on
   success and the caller's comparison before publication.

The C front end, Python translation, interpretation of recognized operations
and transcription of the loop structure remain trusted. Lean does not prove
that Clang preserves ISO C semantics. The [memory proof](memory.md)
now imports selected WP definitions and proves the external byte update
from the frame and per-byte contracts. The solver evidence for those
contracts remains external. See the [WP assumptions](README.md#assumptions)
for the exact buffer, separation and machine conditions. The tests and
proofs make no claim that a compiled binary performs physical erasure.

The [intermediate memory proof](refinement.md#recovery) follows the
argument checks, decoder, verification buffers and publication in one
chunk, including the call inside signing. It derives the output without
assuming a returned-call postcondition.

## What an observer learns

[RecoveryDecisions](../proofs/RecoveryDecisions.lean) derives the two sign
tests, zero test, interval test and carry test from the intended bytes and
profile on successful decoding. The result applies before a provider reply
when the candidate already has the model's recovery guarantee. It also applies
if the provider later fails. No equality of signature bytes or coefficient
magnitudes is required.

For `paired`, the observation keeps the recovery status, output, ordered
decoder decisions and ordered wrapper calls. It preserves the public key,
the full frame and the signature length. It omits the contents of the
unpublished signature at the verifier boundary. Key import and allocation
outcomes must match. Initialization must agree on success. When setup works,
both replies must agree on success versus invalid versus internal error.
The proof does not infer those external decisions from the key.

A malformed response may stop at a different position. For signing,
[the candidate proof](candidates.md) derives the guarantee for every candidate
passing the modeled response checks, before the provider is consulted.
It extends the comparison through the signing gate and charged retries.
See [the wider trace model](flow.md) for address, compiler and physical
leakage limits.

## Reproduce

Follow [the full verification instructions](README.md#reproduce). The source
checks and `sh proofs/check.sh --wire` must both pass. The latter runs three
complementary suites.

- [Wire comparisons](../tests/wire_interface.py) include nine signed fixtures
  verified using OpenSSL. They check separate ordinary verification with the
  known framed bytes and changes to those inputs.
- [Recovery comparisons](../tests/recovery_path.py) use 56 public fixtures
  per build. There is one synthetic response for each profile, three decoder
  rejection cases, eleven invalid argument cases and nine setup or verifier
  outcomes. A [test harness](../tests/recovery_path.c) interposes on provider
  calls and copies. A second temporary build also records the five decoder
  conditions. The harness checks argument pointers, sizes and the empty
  output at verification. The suite compares the exact results, frame bytes,
  call order and decisions with [the extracted program](../tests/RecoveryCases.lean).
  These synthetic fixtures test control flow. They carry no authenticity claim.
- [Candidate comparisons](candidates.md#reproduce-the-comparisons) check
  encoder results, rejected and accepted finishing paths and packet bytes
  in both modes.
