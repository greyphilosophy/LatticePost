# What the hardness investigation established

**The unconditional work bound is open.** We formalized a candidate statement
and proved that a particular collection of evidence cannot establish hardness
on its own. We also measured the cost of producing small proof certificates.
These results leave the security of LatticePost under its
[stated assumptions](assumption-coverage.md) a separate question.

The investigation concerns the 33-profile ML-DSA-65 experiment. It makes no
claim about the separate ML-DSA-44 experiment, concrete SHAKE, production
implementations or security equivalence with a standardized scheme.

| Question | Result | Where to start |
| --- | --- | --- |
| Can a strategy win without a read or a signing request? | Success is at most $2^{-384}$ in the finite wire game. | [`noCalls`](../proofs/Hardness/ZeroCall.lean) |
| Do matching fixed-packet probabilities and very similar signing transcripts suffice? | No. A different verifier satisfies the specified evidence and admits a cheap winning program. | [`evidenceBarrier`](../proofs/Hardness/Transcript.lean) |
| Can every affordable program for the genuine verifier be bounded below half success? | We wrote down the proposition. Its proof and its negation are both open here. | [`Fixed.Hard`](../proofs/Hardness/Claim.lean) |
| Must a Lean proof be prohibitively expensive? | We have small, format-specific exclusions and a large bound for explicit lists. A general proof-cost lower bound remains open. | [Audit and reproduction](../tests/proof_cost/README.md) |

## Why a fixed packet and a chosen packet differ

Imagine a table of independent random 384-bit values. For any cell chosen
in advance, a fixed guess matches with probability $2^{-384}$. If a rule
allows someone to read that cell first and then supply the guess, they can
copy the answer. The fixed-guess calculation remains exactly right.

In LatticePost, the proposed challenge seed helps determine **which cell**
the verifier reads through the rounded public-key equation. The example
explains why an argument must account for the relationship between the
chosen packet and the table. It gives no method for satisfying that
equation on the genuine verifier.

### A counterexample to one proposed inference

For each target payload, fix one response-and-hint body in advance. In the
comparison system, [`patched`](../proofs/Hardness/Sparse.lean) changes the
address rule only for that body. The digest remains in the address. The
new label for this body is independent of the candidate seed. For every
other body, the verifier agrees pointwise with the genuine rule, even when
the table is fixed. Each target gets its own comparison system and program.

Lean proves the following for the two systems.

- [Marginal](../proofs/Hardness/Marginal.lean) counts successes for each
  fixed tag, packet and attempted-message history over a uniform challenge
  table with the other inputs fixed. An eligible packet succeeds with
  probability $2^{-384}$. Ineligible packets never win. These counts do
  not condition on a transcript obtained from the table.
- [Publication](../proofs/Hardness/Publication.lean),
  [Genuine](../proofs/Hardness/Genuine.lean) and
  [Shared](../proofs/Hardness/Shared.lean) keep the private sampling,
  release decision, response and hint bytes. The public transformation
  can update the 48-byte seed. It is the identity for the genuine signer.
  Released packets recover and verify under their own rule. The classical
  simulation allows up to $q+t$ reads for $q$ external queries and $t$
  attempts. The commitment peak bound concerns the internal sampler.
- For a fixed key, expansion, message and table, the chance of changing
  a reply on one fresh signing attempt is at most $2^{-14018}$ **before**
  conditioning on release. At most $2^{384}$ masks can give the specified
  body among at least $2439^{1280}$ possibilities. [`adaptiveClose`](../proofs/Hardness/Transcript.lean)
  bounds the difference in acceptance probabilities of the same adaptive
  classical test by $t\,2^{-14018}$. It observes table reads and signing
  replies. It receives no separate verdict identifying the verifier.

Despite all this agreement, a [fixed copier](../proofs/Hardness/Counter.lean)
wins against the modified rule whenever setup succeeds. It makes three
public reads and zero signing requests. Counting literal bits, bits moved,
four dispatches and the reserved read charges, the price is below $2^{24}$
for every target. For 160 zero bytes in profile 0 the price is 12,669,012
units. [Readiness](../proofs/Hardness/Readiness.lean) and
[Separation](../proofs/Hardness/Separation.lean) account for setup failures.
The resulting success probability is at least
$1-30\cdot 2^{-582}-11\cdot 2^{-280}>1/2$.

The precise theorem [`evidenceBarrier`](../proofs/Hardness/Transcript.lean)
refutes the universal implication

```lean
∀ X, Evidence (template p) X → CopyHard R X
```

Here `Evidence` includes the named shared properties, agreement away from
the body and the classical closeness bounds. `CopyHard` quantifies over the
priced copiers. We have no compilation of those copiers to the gate machine
below. We have also made no transfer of all LatticePost-specific extraction
or quantum results to the changed rule.

The theorem `extraNeeded` says any sufficient extra property for this
implication must exclude the example. [`jointIff`](../proofs/Hardness/Joint.lean)
shows how much stronger one possible requirement is. In this family,
matching the joint counts of acceptance **and** each named cell taking each
specified value, for every packet and history, is equivalent to pointwise
equality of the acceptance predicates. Even exact equality leaves the
computational cost of producing a winning packet to be proved.

### Which submissions count as fresh?

The original fresh-message experiment excludes every attempted payload,
including rejected requests. The counterexample uses that convention.
The current [wire game](../proofs/WireGame.lean) records successfully issued
payload and commitment pairs. A new commitment for an old payload can win
there. The additional case of a different packet at an already issued point
is handled separately in the [strong comparison](strong-comparison.md).

[`freshImpliesWire`](../proofs/Hardness/Marginal.lean) transfers a genuine
fresh-message win to a wire win when the attempted log covers all issued
payloads. The converse in general would require more. With empty histories
`emptyHistory` gives equivalence and `noHistoryCounts` compares the wire
counts directly. The example makes no signing attempts.

## What the work statement covers

[`Fixed.Hard`](../proofs/Hardness/Claim.lean) is a **definition**. It asks
whether every legal program with common caps for local work $w$, outside
reads $r$ and signing attempts $t$ satisfies

$$
w + 2^{22}r + 2^{26}t \le 2^{128}
\quad\Longrightarrow\quad 2\Pr[\mathrm{win}] < 1.
$$

The score uses the current wire freshness rule and averages over a finite
model. Its coordinate arithmetic ranges over ordered fields with a positive
$c$ satisfying $2c^2=1$. The following steps specify the model and narrow
the remaining [work question](unconditional-hardness.md).

| Lean sources | Scope of the result |
| --- | --- |
| [Board](../proofs/Hardness/Board.lean), [PaidBlocks](../proofs/Hardness/PaidBlocks.lean) | Specify $2^{128}$ wires, gates, memory, program loading, branching and ports. The abstract block interpreter translates to wire programs. The translated syntax allows $r+t+1$ read slots including inactive ones. |
| [Bridge](../proofs/Hardness/Bridge.lean), [Compact](../proofs/Hardness/Compact.lean) | `asWire` equates the score with averaged wire success **given** a device realizing the coordinate maps. `boundary` reduces the claim to the largest affordable local budget for each fixed pair of caps $(r,t)$. |
| [FiniteGap](../proofs/Hardness/FiniteGap.lean), [ExpansionTail](../proofs/Hardness/ExpansionTail.lean) | Arithmetic and deterministic completion of the expansion tape. A complete distributional argument for the intended infinite streams and a physical realization of the coordinate maps remain separate obligations. |
| [PacketCount](../proofs/Hardness/PacketCount.lean), [ZeroCall](../proofs/Hardness/ZeroCall.lean) | Profile and encoding counts, output accounting and the zero-call bound. The last result allows arbitrary local states and measurement trees admitted by the wire game. |
| [BatchBound](../proofs/Hardness/BatchBound.lean), [AdaptiveRow](../proofs/Hardness/AdaptiveRow.lean), [RecordBound](../proofs/Hardness/RecordBound.lean) | Algebra for a parallel batch, hybrid comparisons and history-dependent records. Applying these estimates requires bounds on the input terms. Recording a coherent query can change the computation. |
| [LoggedResponse](../proofs/Hardness/LoggedResponse.lean), [LoggedNumbers](../proofs/Hardness/LoggedNumbers.lean), [Costs](../proofs/Hardness/Costs.lean) | Verification identities, counting inequalities and numerical thresholds. Turning those numbers into an average-case cost theorem requires additional probability and conditioning arguments. |
| [AllChallenges](../proofs/Hardness/AllChallenges.lean) | `signedPacket` proves a sufficient condition using a secret witness, a mask in the frame interior and small low parts of its commitment. It gives no cost bound for obtaining these inputs from a public key. |

Knowing the addresses and times of reads still leaves the operations
between those reads to analyze. Once the entire public input is available,
counting reads alone cannot measure the cost of computing a valid response.

## What it costs to prove a claim

[Count](../proofs/Hardness/Count.lean) proves that explicitly listing every
affordable budget triple for a legal program of loading cost at most
$2^{126}$ takes at least $2^{330}$ entries. This includes the empty program.
[Control](../proofs/Hardness/Control.lean) proves that the empty program has
zero success for **all** budgets in a single symbolic argument. The example
explains why an enumeration bound cannot be applied to arbitrary Lean proofs.

[ProofQuery](../proofs/Hardness/ProofQuery.lean) studies a checker that can
see alternatives only by querying labels distinguishing them. With $n$
alternatives satisfying its locality assumption, the deterministic cost is
at least $n$ label charges. With completeness $2/3$ and soundness $1/3$,
the mean cost is at least $n/3$. No such locality premise is established
for the Lean kernel.

We adapted [Krajíček's Definition 3.1](https://arxiv.org/pdf/2104.04711#page=8)
to a fixed generator and Lean certificate relation. With the statement as
free input, charge a program of $L$ bits running for $T$ ticks
$L+\lceil\log_2(\max(1,T))\rceil$. Verification time is separate.
[Information](../proofs/Hardness/Information.lean) proves the tradeoff and
shows why changing the machine matters. A specialized instruction can
encode a known certificate while still paying to write it.

[Tape](../proofs/Hardness/Tape.lean) reduces exclusion through score 45
to two finite tests. The [reproducible audit](../tests/proof_cost/README.md)
found no accepted certificate in either test. **The lower bound of 46
depends on this decoder, machine, imported environment and executable
evidence.** Lean proves the implication from the tests. The exhaustive
search itself is outside that proof. [Budget](../proofs/Hardness/Budget.lean)
addresses transfers between proof prices under stated overhead hypotheses.

There is related work on the difficulty of proving circuit lower bounds,
including [Austrin and Risse on Sum-of-Squares](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2023.31).
Those results concern a different proof system. We have no general lower
bound on the time to discover or verify a Lean proof of LatticePost hardness,
and no independence or impossibility theorem.

## Reproduce

With the [pinned Lean toolchain](../proofs/lean-toolchain), run
`sh proofs/check.sh` from the repository root. It compiles the modules with
warnings as errors and prints axiom dependencies. For the additional
checks use `sh proofs/check.sh --wire --audit` with the
[wire dependencies](wire-proof.md) and [audit prerequisites](../tests/proof_cost/README.md).
