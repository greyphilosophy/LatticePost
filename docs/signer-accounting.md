# What a sequence of signing requests spends

[SignerLoop](../proofs/SignerLoop.lean) indexes attempts by the cumulative
number already charged. The supplied event at each index is a fatal error,
a retry or a release. Preparation can fail before any draw. Invalid requests
and empty allowances spend zero. The model checks the arguments first, then
the budget, then preparation, following `lp_sign`. Fatal outcomes discard the
remaining lifetime allowance. The output model returns a supplied zero
buffer on every non-release. The C memory operation is tested separately.

[SignerSplit](../proofs/SignerSplit.lean) proves `splitCall`. On a valid,
prepared request, splitting a cap into two and continuing only on exhaustion
is equivalent to the combined cap, including the number of charged positions.
Both calls use the same request and the same indexed events. A fresh setup
failure in the second call would violate the premise.

[SignerHistory](../proofs/SignerHistory.lean) lets the actual sequence change
jobs and limits. The cursor counts charged positions even if the key loses
its remaining allowance. The charged indices form one contiguous interval
without repetition. A fatal outcome leaves no future positions to charge.
Each released value has a witness at an index charged to the matching job.

The results describe one sequential handle. They permit any fixed realization
of the events. They make no assumption about independent draws and imply no
bound on success probability or wall-clock time. Distinct positions can have
identical byte values. Object validity, the provider, the contents of a
concrete output buffer, erasure, concurrency and compiler behavior are outside
the model. Run `sh proofs/check.sh` to check the theorems and `sh reference/check.sh`
for executable comparisons.

[SignerCount](../proofs/SignerCount.lean) counts all fixed-length tapes
over a finite alphabet, retaining multiplicities. For a fixed job and
event function, the number of releases is `wins d s r n`, where `d` is
the alphabet size, `s` the number of releasing draws and `r` the number
of retrying draws. The fatal count uses the same formula with the
fatal count in place of `s`. Exhaustion takes exactly `r^n` tapes.
The sum is `d^n`, including cap zero. Reading the counts as probabilities
requires uniform independent draws conditional on the fixed environment.

[InputWords](../proofs/InputWords.lean) proves the two inverse laws between
four-byte little-endian buffers and 32-bit words. [ByteJobs](../proofs/ByteJobs.lean)
instantiates the report theorem with the actual 4,276-byte and 5,300-byte
buffer sizes. It tracks a released byte string to a successful draw at a
charged position. For each modeled request, the mode-specific report
theorem then proves recovery and ordinary verification of those bytes.
The two sizes refer to private trial input, separate from the 2,420-byte
and 3,309-byte public results. No randomness assumption enters these laws.

## Reusing one handle

[SequenceReports](../proofs/SequenceReports.lean) counts both the number
of releases and the event that every request releases. It applies to a
fixed list of prepared requests with a lifetime allowance at least the
sum of their caps. All requests share a single indexed tape. Success
uses just the prefix it needs. An ordinary exhaustion permits the next
request. A fatal stop disables the remaining requests.

[HeldPlan](../proofs/HeldPlan.lean) checks the five cumulative caps
1, 32, 512, 4,096 and 131,072. The test adds only the difference to the
next cap. Its invalid-length and zero-cap probes charge no attempts.
For 64 requests the maximum reservation is 8,388,608. An earlier fatal
stop can prevent more than one later release. Weighting each of the 64
caps by the number of later jobs gives 264,241,152, which is below $2^{28}$.

[Survival](../proofs/Survival.lean) bounds the resulting loss relative
to processing every request even after an earlier fatal stop. With
fresh independent uniform private input bytes, fixed prepared requests,
a fixed key and a challenge source that fills every entry,
[MixedJobs](../proofs/MixedJobs.lean) and [PlanStudy](../proofs/PlanStudy.lean)
bound the expected number of lost later releases by $2^{-388}$ for
mode 44 and $2^{-281}$ for mode 65 in this schedule. Only mask shortages
are charged in this comparison. Ordinary exhaustion can still be common.
The estimates give no lower bound on the probability that all 64 finish.
