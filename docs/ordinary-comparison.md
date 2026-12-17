# How close is LatticePost to ordinary ML-DSA-65?

**For a fresh-message forgery, the comparison is one-way and conditional.** Without prior signatures, the very same signature passes the ordinary verifier on the recovered frame. With adaptive signing requests, we can still run the adversary once and use the same final signature. We pay for simulating its earlier interactions. The bound includes a Module-LWE advantage and a digest collision probability. There is no separate SelfTargetMSIS term when we take ordinary forgery security as a premise.

This is a comparison of mathematical games. The [Lean guide](../proofs/README.md#comparison-with-ordinary-ml-dsa-65) lists the checked theorems. No bit security, reverse reduction or equality of running times follows.

A [second quantum comparison](conditional-128.md) avoids the decision term when the reader is given the genuine low column as well as the rounded key. It assumes a stronger key-only game. The [rounded-key proof](rounded-bridge.md) quantifies exactly how much an individual reader's success changes when those low digits are replaced by a compatible private draw. It connects the ordinary game to a seeded byte verifier across all 33 profiles. The classical comparison on this page keeps the standard rounded input.

## What is being compared?

A [separate Lean proof](quantum-forgery.md) treats superposition queries with classical signing and submissions across all 33 profiles. The three-profile Lean game described here remains classical.

Use the [classical expanded-key model](security-proof.md#1-model-and-security-games) and one key. Write $t=As_1+s_2$, $p=\operatorname{Power2Round}(t)_1$ and $q=8380417$. The public input includes the expanded matrix $A$ and the **rounded** column $p$. The public label and independent auxiliary functions are fixed for one run. Both the strategy and the digest depend on the key only through its public input.

* On the LatticePost side, the adversary can request signatures on any of the three profiles, observe retry counts and failures, and choose later queries based on the results. A win requires a valid signature decoding to a frame never requested, including failed requests.
* On the ordinary side, the reader supplies an explicit message and signature. It has **zero ordinary signing calls**. The ordinary verifier uses the original hash oracle, the same public key, empty context and the recovered frame as the message. It checks the response norm, hint weight and all 48 challenge bytes. It has no recovery requirement. This is a key-only forgery experiment. A chosen-message adversary can always use that strategy and ask for no signatures.
* The verification equations correspond to [FIPS 204, Algorithms 3, 6, 8 and 35](https://doi.org/10.6028/NIST.FIPS.204). Lean works with symbol frames, mathematical signatures and public digest functions. Instantiate the digest with the specified domain, profile, payload and public-key hash. The injectivity of the byte framing, canonical encodings, seeded setup and concrete hash implementations are outside this theorem.

For **no signing requests**, [NoSigning.lean](../proofs/NoSigning.lean) proves exact equality of the two scores for the forwarded strategy for every fixed key and oracle. No Module-LWE assumption or oracle programming is needed for this special case. This does not turn an arbitrary ordinary forgery into a response that decodes to its signed message.

## Why forwarding alone fails with signing requests

The adversary expects a signature whose response decodes to the requested message. An ordinary signing service provides no such guarantee. For example, in a single ideal full-width trial each of the 1280 mask coefficients has $2^{20}$ choices. The displacement has magnitude at most 196. Landing in the required response box forces the mask into its enlarged box. This happens with probability at most $(524483/2^{20})^{1280}<2^{-1279}$ for profile 1, $(262437/2^{20})^{1280}<2^{-2557}$ for profile 2 and $(175089/2^{20})^{1280}<2^{-3305}$ for profile 6. These are per-trial bounds before ordinary rejection. They do not bound the conditional distribution of a returned signature. The comparison below uses no such filtering.

## The comparison

Let $Q=q_H+1$ include final verification and $T=512q_S$ reserve all signing attempts. Let $P_{\rm LP}$ be honest-game forgery success and $P_{\rm ord}$ success of the constructed ordinary reader. Set $\delta=T(2Q+T)/2^{2303}$. The challenge hash $H$ is an ideal classical random function. The public challenge expansion can be fixed, independently of $H$. The same expansion is used everywhere.

For input $(A,t)$, define two decision experiments.

1. **Full input.** Run the existing [signing simulator](security-proof.md#3-exact-simulation-of-an-independent-challenge-attempt) with this $t$. It answers hash queries through a private dictionary of overrides. Score a fresh-frame forgery using the adversary's view. Write $S$ for the probability with a structured MLWE input and $U$ with an independent uniform column. [Theorem 1](security-proof.md#5-the-simulation-theorem-and-its-classical-proof) gives $|P_{\rm LP}-S|\le\delta$.
2. **Rounded input.** Keep only $p$ and sample **one** compatible synthetic column $\hat t$ as described below. Keep it fixed across all calls. Run the same simulation with $\hat t$. On a submission decode the frame and drop it if its digest matches any prior signing request. Otherwise give the frame and the original signature to the ordinary verifier. Write $P_{\rm ord}$ for the structured-input case and $V$ for the uniform case. The reader only needs $(A,p)$, public functions and private randomness.

Let $C$ be the probability in the **uniform full-input** game that a winning fresh frame shares its digest with a requested frame. This provides a collision on distinct frames. If the digest is fresh, every override is at a different digest prefix, so the verification point agrees with the original oracle. This proves equality even for the **seed**, without relying on the expansion being injective. [PairTransfer.lean](../proofs/PairTransfer.lean) carries this argument through every retry. Exact lifting on uniform inputs then gives

$$
U=C+V.
$$

In particular $P_{\rm LP}\le P_{\rm ord}+|S-U|+|P_{\rm ord}-V|+C+\delta$. A single decision experiment gives a sharper expression. Flip a fair coin and either use the first test or complement the second. Its acceptance probabilities are $(1+S-P_{\rm ord})/2$ and $(1+U-V)/2=(1+C)/2$. With $D$ their absolute difference, [PairedTest.lean](../proofs/PairedTest.lean) proves

$$
\boxed{P_{\rm LP}\le P_{\rm ord}+2D+C+\delta.}
$$

Here $D$ is the distinguishing advantage against **decisional Module-LWE** for the specified test at its actual resource cost. One test run executes one branch. The factor two comes from the coin. There is no replay, square root, query multiplier on $P_{\rm ord}$ or loss proportional to the inverse probability of a response box. This route uses an ordinary forgery assumption in place of independently estimating the self-target problem. It leaves the difficulty of the ordinary game and the MLWE test open.

## Why the synthetic column works

For a coefficient $x$ represented in $[0,q-1]$, its public digit is $k=\lfloor(x+4095)/8192\rfloor$. Each cell begins at $\max(0,8192k-4095)$.

| Public digit | Number of compatible coefficients |
| --- | ---: |
| 0 | 4097 |
| 1 through 1022 | 8192 |
| 1023 | 4096 |

For each coefficient independently draw $r$ uniformly below $33562624=4097\cdot8192$. Add $r\bmod w$ to the cell start, where $w$ is its size. Each possible result has the same number of preimages in its cell. The endpoints matter.

[RoundLift.lean](../proofs/RoundLift.lean) proves the exact joint law by swapping the within-cell rank of $x$ with $r\bmod w$, keeping the quotient of $r$ by $w$. Swapping twice restores both values. The product of these permutations preserves the uniform distribution and leaves all public digits unchanged. [KeyOnly.lean](../proofs/KeyOnly.lean) applies this identity to the complete interactive experiment.

The argument never claims that the real low parts of a structured MLWE key are independent uniform samples conditional on its public key. The two decision experiments account for exactly that gap. Nor does the reduction need to recover the actual low parts from the compressed key.

## What the bound means for work

At $Q,q_S\le 2^{128}$ the simulation term is at most $2^{-2028}$. If the independent 512-bit ideal digest sees at most $2^{128}$ distinct evaluations including internals and verification, the birthday bound gives $C<2^{-257}$. For a fixed digest this remains a separate computational term. The two probability statements below are examples in this model.

* If $C\le1/16$ and $P_{\rm LP}\ge1/2$, then $P_{\rm ord}\ge1/4$ or $D\ge1/16$. The Lean theorem `half` checks the constants, including the factor two in the denominator of the paired experiment.
* More generally, success $\epsilon$ transfers with at least $\epsilon/2$ whenever $2D+C+\delta\le\epsilon/2$. A bound on the simulation error alone cannot establish this premise.

The key-only reader runs the adversary once, takes at most $q_H$ base challenge reads before judging, and performs up to $512q_S$ local attempts. It needs 1536 independent lift draws, storage for at most $q_S$ successful overrides, a history of requested digests and one final verification. A dictionary implements overrides at the point of a query. The proof's sums over all keys, tables and tapes define probabilities. They are not steps in a proposed implementation. Each MLWE test also pays for its simulated environment. The collision experiment uses one simulation on an independent uniform input. All bounds must be evaluated at these **larger** costs. Lean checks read counts and finite probabilities. It does not assign gate costs to the strategies, sampling, arithmetic or oracle implementations.

## What changes if the true full column is available?

With the actual $t$ as auxiliary input, keep the structured distribution throughout. Let $C_s$ denote the corresponding structured collision event and $P_{\rm full}$ ordinary success with this extra input. [ExpandedComparison.lean](../proofs/ExpandedComparison.lean) proves

$$
|P_{\rm LP}-(P_{\rm full}+C_s)|\le\delta.
$$

[FIPS 204 §6.1](https://nvlpubs.nist.gov/nistpubs/fips/NIST.FIPS.204.pdf) describes the expanded public value and the compressed encoding. A standard public-key challenger gives the encoding. It does not hand out the full column. If an independent setup is proposed to supply that column using a standard signing service, one must bound its failure probability, count its cost, and keep its signed messages disjoint from every possible output frame. Under a coupling with the same key, base functions and run coins, a wrong supplied value costs at most its unconditional probability. The generic `setupLoss` lemma checks that last step only. This comparison assumes no such setup for ordinary keys.

## Seeded keys and implementation limits

The [seeded appendix](seeded-model.md) gives a paper argument under additional independent ideal-function assumptions. The separate [quantum proof in Lean](seeded-proof.md) verifies the ideal seeded comparison with an explicit combined read cap. In that model the LP side pays the appendix's hidden-key override and any relevant finite-buffer terms. For the ordinary key-only endpoint, an ideal seeded challenger supplies $(\rho,p)$. Use the public matrix function at $\rho$ for $A$. In the reference simulation the hidden root and short-vector tables are independent of the key, so the reader can supply fresh private tables for those roles to its inner strategy. The ordinary verifier on these frames uses neither hidden role. Share the public matrix, public-key hash, message digest, challenge expansion and base challenge function with the verifier. This realizes the reference endpoint under the appendix's separated interfaces. It requires consistency on repeated queries and the cost of simulating the extra tables. The three-profile classical theorem here stops at expanded keys. The separate [byte-level proof](../proofs/RoundedEndpoint.lean) checks the seeded endpoint for the quantum-query model.

The comparison covers single-key, classical fresh-frame forgery. It says nothing about equal running times, the converse implication, re-signing a previous message, arbitrary key leakage, side channels, cross-protocol keys or quantum queries. It does not transfer a NIST category or certify the JavaScript signer. In particular, replacing the ideal challenge oracle by a fixed SHAKE implementation is an additional assumption.
