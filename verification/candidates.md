# Signing candidates before publication

**What happens if the signer reconstructs a candidate and the verifier then
refuses it?** In both modes the model recovers the requested message before
seeing the reply. The signing call treats a refusal as a fatal error. It
returns a zero signature buffer and retires the key. Ordinary trial rejection
takes a different path and can retry while both budgets allow it.

The recovery argument covers every candidate admitted by the modeled
finishing checks, including those that are never issued. It needs no
assumption that the provider is correct or that the candidate is an authentic
signature. Authenticity is a separate question in the [verification guide](recovery.md).

## Proof outline

| Stage | Checked result |
| --- | --- |
| [Encoder](../proofs/CandidateEncode.lean) | The arithmetic extracted from the two C encoders yields the requested message's lower endpoints and leaves a zero quotient on all 33 profiles in each mode. |
| [Finishing checks](../proofs/CandidateFinish.lean) | The accumulated failure bit can be clear only if both unsigned checks pass at every coefficient. These checks imply the required interval and absolute bounds over the full signed range supplied by the C contract. Successful masking preserves every byte. |
| [Computed hint bytes](hints.md) | Given response and residual vectors, the extracted finishing operations yield the exact serialized suffix or clear it. Successful hints round-trip through the sparse decoder. |
| [Packed response](../proofs/CandidateRecovery.lean) | The accepted response occupies the correct byte window. Its unpacking and interval decoding give the requested bytes. `beforeVerification` proves the recovery guarantee and `publicDecisions` determines the five decoder observations for any provider. |
| [Release and refusal](../proofs/CandidateGate.lean) | The caller's final comparison succeeds whenever it is reached. `refusalStops` applies after any number of ordinary retries within the budgets. The failed check uses one attempt, ends the call with an error, zeros the output and leaves no further key budget. |
| [Paired jobs](../proofs/CandidateTrace.lean) | Under the conditions below, `pairedRun` gives the same charged count, outcome class, remaining budget and visible recovery history for two runs. |

A candidate in this proof contains arbitrary response coefficients in the
range from −2Q to 2Q, arbitrary seed and trailing hint bytes of the correct
sizes, a buffer-completion flag and an arbitrary list of additional rejection
bits. This lets the proof reason about the recovery path independently of
how the products and residuals were computed. Those details still matter for
determining which candidates are selected and whether their signatures verify.

## Scope of the paired result

Both jobs use the same public key, mode, profile, intended message, starting
position and available attempts. At each charged position the two executions
must match on whether they fail before finishing or finish with the same
trial status. At a candidate check they must also agree on key import,
allocation and initialization outcomes. If verification proceeds they must
agree on the reply class, namely success, invalid or internal error.

The theorem **derives** equality of decoder decisions, wrapper call order,
verification frames and public output behavior. It permits different
candidate bytes, including for failed verifications. It excludes unpublished
signature contents from the verifier-call observation and compares the
status of release separately from the deliberately returned signature bytes.
No agreement is required on unused future attempts.

This leaves open whether the retry and provider outcomes themselves are
independent of private data. The trace is a sequence of modeled events,
without hardware timing, physical measurements or provider internals.

## Which parts check C directly?

[Source extraction](../tests/source_candidate.py) checks the pinned public
reference in both builds. It matches the encoder, field writer, finishing
loops, attempt return and signing-loop calls. It emits the [typed expressions](../proofs/CandidateSource.lean)
for division, interval construction, bounds, response fields and masking.
The loop and event models interpret those operations in Lean.

The separate [Frama-C WP checks](README.md#coverage) establish the interval
and absolute bounds in the actual C arrays at the call of recovery. They
also check byte preservation by the successful final mask and clearing of
the rejected suffix. The finishing proof uses the byte identity in
[WordFacts](../proofs/WordFacts.lean) as an imported ACSL arithmetic fact.

The [writer proof](writer.md) connects the extracted byte updates to
`packed` and the recovery guarantee. WP checks the byte equations and
the zeroing loop. Lean proves that the transcribed equations determine
the packed output, including shared bytes and the hint boundary.
The translation, loop transcription, connection between ACSL and Lean and
the external function contracts remain trusted. The general candidate
theorem allows arbitrary hint bytes. [HintRecovery](../proofs/HintRecovery.lean)
specializes it to the bytes computed from the residual vectors.

## Reproduce the comparisons

Follow the [verification instructions](README.md#reproduce), including the
source checks. Run `sh reference/check.sh` for the independent signing tests.

- [Candidate comparisons](../tests/candidate_path.py) use public synthetic
  data for 66 mode and profile pairs. They compare the entire lower endpoint
  array, status and packet bytes between [C](../tests/candidate_path.c) and
  [Lean](../tests/CandidateCases.lean). Five cases per pair cover both
  endpoints, values just outside the interval at the first and last positions
  and a residual rejection after all response checks pass. The C harness also
  checks scan counts, decode results and suffix clearing.
- [Signing tests](../tests/reference.c) use a fixed public fixture. They
  exercise zero, one and three preceding retries. The real provider must
  first accept the fixture. The test then passes through success or reports
  one of three unsuccessful replies to the caller. Across both builds these
  24 cases check the exact signature on release, clearing on error, draw
  counts, key retirement and refusal of a further call with the retired key.
  All interposition is confined to the test translation unit.
