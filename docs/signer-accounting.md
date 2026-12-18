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
