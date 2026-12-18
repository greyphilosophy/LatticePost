# What would prove an unconditional 128-bit work lower bound?

**Open research question.** Can we prove that every algorithm in a specified computing model needs more than $2^{128}$ units of work to forge at a fresh LatticePost verification point with probability at least one half?

The [findings and Lean proofs](hardness-findings.md) give a finite candidate model, the zero-call bound, a counterexample to one proof strategy and limits on what we can infer from proof costs. The target [`Fixed.Hard`](../proofs/Hardness/Claim.lean) is a proposition awaiting proof.

The essential word is **every**. An algorithm that reaches half success in a trillion steps gives an upper bound on the work needed. A lower bound explains why all cheaper algorithms must fail to reach the target, including algorithms nobody has thought of yet.

Here *unconditional* means the proof uses no unproved computational hardness assumption. The rules of the game and the machine still matter. A theorem about ideal random functions covers that experiment. A claim about the concrete SHAKE implementation would require a separate argument.

## 1. State exactly what must be proved

Use the [current work reservation](conditional-128.md#work-and-memory) as the first target. Fix a machine model $M$ and the experiment below. Let $W$ bound local work, $r$ bound the adversary’s calls to the ideal streams, and $T$ bound signing attempts. For every admissible adversary $A$ and every triple of nonnegative integer caps that covers all its execution paths, prove

$$
W+2^{22}r+2^{26}T\le 2^{128}
\quad\Longrightarrow\quad
\Pr[\mathrm{Win}(A)]<\tfrac12.
$$

An equivalent formulation says that a success rate of at least one half forces **every valid reservation** above $2^{128}$. Equality at the work budget is included. Equality at one half would violate the claim.

- Fix the algorithm and any permitted advice before sampling the experiment. The algorithm can adapt after seeing the public key and subsequent replies.
- For each such algorithm, average over key generation, the ideal functions, signing randomness, private coins and measurement outcomes. Finding a single difficult key would leave this average unresolved.
- Keep the concrete parameter set and the numerical constants. A statement about how a family grows as its dimension tends to infinity needs an explicit bound at this instance.
- This target allows success probabilities far above $2^{-128}$. The [small-probability goal](conditional-128.md#a-separate-probability-goal) has its own workload and theorem.

**Which budget?** A common reservation can exceed the largest amount spent on any single path. For example, suppose two branches each spend half the budget on local work. One spends the remaining half on reads, the other on attempts. Each path fits, but the three separate maxima sum to $1.5$ budgets. A theorem covering all algorithms with a per-path total at most $2^{128}$ would be stronger. Prove that version explicitly before claiming it. Expected work and parallel elapsed time are separate measures as well.

## 2. Specify the forgery experiment

Use [the byte-level game](wire-proof.md) and its [Lean definitions](../proofs/WireGame.lean) as the reference.

| Choice | Requirement for this claim |
| --- | --- |
| Key and profiles | Generate one fresh key. Give the adversary the rounded public key. Allow adaptive use of all 33 profiles under the same key. |
| Random functions | Specify the joint distribution of the ideal streams, including shared prefixes and repeated queries. Allow the modeled coherent queries. Preserve the relationships between setup, signing and verification. |
| Signing access | Allow adaptive classical attempts, successful signatures and generic rejections. Charge each attempt. Record each successful issue by payload and reconstructed commitment. A rejection adds no issued pair. A fatal error ends the experiment without a win. |
| Win condition | A final submission must decode to a canonical frame, satisfy recovery and verification, and identify a payload and commitment pair never issued under this key. [Packet verification](../proofs/WirePacket.lean) connects the tag and signature bytes to this condition. |
| Outside the claim | Multi-key security, additional leakage, concrete SHAKE behavior and the correctness of a particular signer require their own coverage. |

The [original fresh-message experiment](security-proof.md) excluded every attempted frame, even on failure. The [comparison proof](../proofs/Hardness/Marginal.lean) keeps that rule explicit and proves agreement for empty histories. The [strong comparison](strong-comparison.md) separately covers a different packet for an already issued pair.

An adversary may succeed without recovering a private key. A proof about secret recovery alone would therefore need a separate implication covering **every** successful forgery.

## 3. Define what one unit buys

The current [resource schedule](resource-bounds.md) assigns example prices. A lower-bound proof needs a definition of a legal computation that can be checked without knowing whether it wins.

| Part of the model | What the definition must settle |
| --- | --- |
| Local computation | Specify elementary gates or instructions, operand widths, permitted constants, precision and costs. Account for preparation, arithmetic, measurements, classical control and producing the submission. |
| Quantum operations | State which states and transformations can be prepared at each cost. Include intermediate measurements and adaptive branches. Justify the representation of complex amplitudes if using the existing real-coordinate formalism. |
| Memory and advice | State initial memory, addressing rules, coherent access costs and the treatment of precomputation, program size and nonuniform advice. Specify any free data. Exclude hidden key or oracle advice unless the game explicitly provides it. |
| Interfaces | Define input and output lengths, allowed oracle queries, the cost of long responses and what the challenger computes. Show that the fixed prices cover the chosen interface, or recompute the budgets. |
| Composition | Count all processors' work, repeated runs and cleanup where required. Charge every restart and account for its probability. Bound any approximation error. |

Two checks guard against a vacuous result. Show how ordinary example programs fit the model. Then prove that **all** computations covered by the claim have a faithful representation in the proof. For example, [`Wire.Strategy`](../proofs/WireGame.lean) permits a normalized initial state indexed by the public key. Normalization alone says nothing about the cost of preparing it.

## 4. Supply the missing mathematical argument

There are two ways to finish this unconditional claim. Either would suffice.

### Prove the bound directly

Prove an upper bound on winning probability for every permitted program at the stated cost. The proof must still constrain the computation once it has read all the public data. One possible proof pattern is to identify a quantity whose initial value is bounded, prove how much each permitted operation can change it, and show that winning half the time would require more change than the budget allows. This is a proposal for organizing a proof. No such quantity with the required bound has been established here.

**A small example of a complete lower bound.** Take $n$ independent fair bits and ask whether the number of ones is odd. Allow classical reads of individual bits. Fix the random choices of the algorithm. For any sequence of queries and answers that stops after reading fewer than $n$ distinct bits, an unread bit remains fair. Flipping it preserves everything the algorithm saw and reverses parity. Thus any yes-or-no answer succeeds exactly half the time. Averaging over observed answers and coins proves that every algorithm capped at $n-1$ reads succeeds with probability at most one half. This covers all adaptive classical decision trees in that model. The argument runs out as soon as every bit is known.

### Use the existing reduction and prove its premises

For each forger $A$, the [one-run comparison](rounded-bridge.md) constructs an ordinary public-key reader and a Module-LWE decision test. Write $O_A$ for the reader's forgery probability and $D_A$ for the test's absolute difference in acceptance probabilities. With the specified digest estimate, [`witness128`](../proofs/Rounded128.lean) gives

$$
\Pr[\mathrm{Win}(A)]\le O_A+2D_A+2^{-39}.
$$

One sufficient way to complete this route within the ideal model has three obligations.

1. **Represent and pay for the computations.** For every eligible $A$, prove the two constructed programs implement the stated games with each cost at most $B=2^{128}+2^{122}+2^{113}$. Include their auxiliary tables, private sampling and memory. Show that the machine model satisfies the realization predicates used in Lean.
2. **Justify the error terms.** Establish the [structured digest collision estimate](conditional-128.md#how-digest-collisions-enter) for this precise oracle interface, including independence and query counts, or prove a replacement. Include any additional approximation or simulation error in the final inequality.
3. **Prove the computational bound.** In the exact model, prove $O_A+2D_A<1/2-2^{-39}$ for every eligible $A$. Separate bounds $O_A\le1/16$ and $D_A\le3/16$ suffice because $7/16+2^{-39}<1/2$. Whether all eligible programs satisfy these bounds remains open.

The third obligation can be narrower than proving two independent hardness conjectures. The two scores come from the **same forger**. A joint inequality for all such pairs suffices, even if the worst cases for the two terms occur at different forgers. Consider two hypothetical pairs of scores. These numbers illustrate the arithmetic only.

| Forger | $O_A$ | $D_A$ | $O_A+2D_A$ |
| --- | ---: | ---: | ---: |
| A | $1/4$ | $1/32$ | $5/16$ |
| B | $1/16$ | $5/32$ | $3/8$ |

Both joint scores leave room for the error term. Combining the largest $O_A$ and the largest $D_A$ would give $1/4+2(5/32)=9/16$, too large to certify the goal. A joint proof must still cover every eligible forger.

A direct proof of the original game could bypass these three reduction-specific obligations. Either route must establish coverage of the chosen machine and the advertised resources. A rigorous paper proof would answer the mathematical question. To call the result fully machine-checked, also formalize every remaining mathematical step and audit the final theorem's hypotheses and axioms.

## 5. Locate the gap in today's evidence

| Existing result | Precise limitation |
| --- | --- |
| 43 quantum coefficient reads for the decision problem and 1,104 for the seed target at $7/32$ | The [input-access arguments](input-queries.md) concern two different reduction games. Their counts cannot be added. Lean checks the arithmetic, with parts of the quantum argument on paper. |
| 26,700 two-wire gates for the seed target at $7/32$ | [`GateCone.gateMinimum`](../proofs/GateCone.lean) covers deterministic gates with separate output wires. It measures how much input can influence the answer. |
| Conditional work theorems | The [Lean statements](../proofs/Rounded128.lean) take computational bounds and realization evidence as hypotheses. Checking an implication leaves those hypotheses to be established. |

There are only 1,536 coefficients in the column used in the input-access model. Reading each once gives the entire column. When local computation is free, a lower bound based solely on access to that column cannot force $2^{128}$ reads. The [quantum query model of Beals et al., §3.2](https://arxiv.org/pdf/quant-ph/9802049#page=3) illustrates the distinction between an input query and the operations between queries. These coefficient reads are also different from the outside stream calls counted by $r$.

## Acceptance checklist

- [ ] A reviewer can reconstruct the exact game, distribution, success threshold and cost model from the statement.
- [ ] The proof covers every algorithm in the claimed class, with all permitted initial information, branches and oracle access.
- [ ] The lower bound still applies after the public input has been read in full.
- [ ] All reductions used preserve the required distributions and have proved cost and probability bounds.
- [ ] The numerical inequality is strict at the advertised budget after all losses.
- [ ] No unproved hardness premise, hidden implementation assumption or circular definition of an eligible program remains.
- [ ] The published claim names the model and scope. Any remaining paper arguments are distinguished from machine-checked results.

**Status of the machine model.** [Board](../proofs/Hardness/Board.lean) now fixes a gate set, memory and program costs. [`asWire`](../proofs/Hardness/Bridge.lean) proves equality of success scores given the `Realizes` hypotheses. [PaidBlocks](../proofs/Hardness/PaidBlocks.lean) accounts for the translated program's extra read slots. A complete realization and distribution argument, coverage of the intended computations and the universal success bound remain open.
