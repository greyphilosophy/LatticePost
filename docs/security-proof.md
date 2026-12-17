# Security of the LatticePost interval signer

**Research draft · 16 December 2026 · version 1**

Scope: [the three recovery profiles](../ML-DSA-65-intervals.mjs) with ideal randomness and an ideal challenge hash. This is a mathematical argument for review. The [Lean guide](../proofs/README.md) identifies the parts checked by machine. The full argument still needs independent review and formal verification.

The original game below excludes every frame submitted to the signer, including failed requests. For the later game that counts new valid packets even on previously requested frames, see the [strong comparison](strong-comparison.md#what-counts-as-a-win). The [research summary](research.md) compares the two games and reports measured signing costs.

## Results at a glance

See the [production assessment](production.md) for deployment limits. A [quantum follow-up](quantum-comparison.md) gives a separate comparison with the ordinary verifier for the 33-profile model. It tightens the hidden changes in the seeded setup and on rejected attempts. A [separate direct proof in Lean](quantum-simulation.md) covers the complete adaptive signing comparison for a finite expanded-key game. It uses a different bound from §6. Lean verifies the [ordinary-forgery comparison](quantum-forgery.md) for that expanded-key game and the [extension to ideal seeded keys](seeded-proof.md) with explicit setup reads.

The [larger-payload extension](wide-profiles.md) gives a separate classical result for 33 mathematical profiles and any fixed total attempt budget. It covers adaptive stopping after generic rejections. The constants and 512-attempt interface below remain those of the three implemented profiles.

The question is whether observing many signatures on messages of one's choice helps recover the key or sign a new message. We allow repeated requests, switches between profiles and observation of the number of attempts, including exhausted requests.

| Result | What it requires |
| --- | --- |
| A successful honest signature recovers and verifies. Each feasible signature has equal probability per attempt for a fixed message. | Exact arithmetic, uniform independent masks. The hash functions can be fixed. |
| An efficient simulator can answer signing requests using the unrounded public relation $t$. | Programmable challenge random oracle. Section 5 treats classical queries and section 6 gives a quantum-query argument for review. |
| Recovering the signing vector $s_1$ implies a distinguisher for decisional Module-LWE, up to stated errors. | Simulation and the expanded-key distribution in section 1. No forgery assumption. |
| A fresh-message forgery implies a digest collision, a Module-LWE distinguisher or a solution to a specified self-target problem. | Same model. The self-target assumption retains the public challenge **seed** interface. Section 8 also gives a classical bound using ordinary short kernel vectors. |

The bounds below are finite inequalities. No concrete security category follows. The key-recovery theorem is narrower than a guarantee against all information leakage. The estimate for quantum queries needs particular scrutiny.

## 1. Model and security games

Use [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204), algorithms 6–8 and 35–40, for the ring operations, encoding, rounding and hints. The following specifies the experiment where the proof applies.

* $R=\mathbb F_q[X]/(X^{256}+1)$, $q=8{,}380{,}417$. All bounds on ring elements use centered coefficient representatives. There are $n=1280$ response coefficients and 1536 commitment coefficients.
* In the **expanded-key model**, sample $A$ uniformly in $R^{6\times5}$. Sample $s_1\in R^5,s_2\in R^6$ independently with each coefficient uniform on the nine integers from $-4$ through $4$. Set $t=As_1+s_2=8192t_1+t_0$ using Power2Round, so $\|t_0\|_\infty\le4096$. Publish $A,t_1$ and an independent 32-byte label $\rho$ used in the public-key encoding. The model supplies $A$ directly in place of ExpandA. The proofs even allow revealing $t$ at setup. Knowledge of $t$ is **not** assumed obtainable from $t_1$ alone.
* A message $m=(b,M)$ has $b\in\{1,2,6\}$ and respectively 160, 320 or 413 payload bytes. Let $P(m)$ be the code's injective `frame`, including the profile and fixed ASCII domain label, distinct from $\rho$. With empty FIPS context, let $\mu=G(tr\parallel 00\,00\parallel P(m))$ be the 64-byte digest, where $tr$ hashes the encoded $(\rho,t_1)$ and each 00 is a zero byte. Let $E$ be the injective 768-byte encoding of 1536 base-16 digits.
* $H$ is an independent uniformly random function from 832-byte strings to 48-byte seeds. A public total map $F$ takes such a seed to a signed weight-49 challenge with coefficients in $\{-1,0,1\}$. Set $C=H(\mu\parallel E(w))$, $c=F(C)$. The other functions, including $G$, the public-key hash and $F$, are fixed public functions or independent public oracles. They do not call $H$. No uniformity of $F(C)$ is needed through section 7. All reductions have the same auxiliary functions and account for their evaluation. Public algorithms are available coherently in the quantum model.
* Put $\gamma=261888$, $\alpha=2\gamma$, $\beta=196=49\cdot4$. Then $q=16\alpha+1$ and $\|cs_i\|_\infty\le\beta$ by negacyclic convolution. Write $D,L$ for HighBits and LowBits.

Read the little-endian payload integer as 1,280 digits in base 2, 4 or 6 respectively, least significant digit first. Its symbol $j$ chooses the $j$th integer interval, numbered from zero.

| $b$ | Target intervals in order | Width $W$ | Mask width $S=W+392$ |
| --- | --- | ---: | ---: |
| 1 | $[-524091,-1]$, $[1,524091]$ | 524091 | 524483 |
| 2 | $[-524090,-262046]$, $[-262045,-1]$, $[1,262045]$, $[262046,524090]$ | 262045 | 262437 |
| 6 | $[-524091,-349395]$, $[-349394,-174698]$, $[-174697,-1]$, $[1,174697]$, $[174698,349394]$, $[349395,524091]$ | 174697 | 175089 |

Profile 6 rejects any decoded integer at least $256^{413}$ before verification. [SixCodec.lean](../proofs/SixCodec.lean) proves the base-six integer round trip and uniqueness for 1,280 valid digits. The abstract Lean game allows all six-symbol words. A byte-level strategy restricts its requests to canonical words and can win only on a canonical word. Extend the digest to the unused words arbitrarily for the simulation. When using the forgery comparison, a strategy can discard an invalid final word before submitting it, or submit a fixed out-of-bound response instead. No winning event then uses that extension. The correspondence to the JavaScript byte operations remains outside Lean.

Let $B_m$ be the product of the selected intervals and $Y_m$ its expansion by $\beta$ on each side in each coordinate. One attempt draws $y$ uniformly in $Y_m$, sets $w=D(Ay)$ and derives $C,c$ as above. Compute

$$
z=y+cs_1,\qquad r=Ay-cs_2,\qquad v=ct_0,\qquad h=\operatorname{MakeHint}(-v,r+v).
$$

Accept exactly when

$$
z\in B_m,\quad \|L(r)\|_\infty<\gamma-\beta,\quad
\|v\|_\infty<\gamma,\quad \mathrm{wt}(h)\le55.
$$

Return $(C,z,h)$ on success. Otherwise use fresh independent coins. After 512 unsuccessful attempts return $\bot$. The classical signing oracle returns the attempt count with either outcome. Only the count and result are observable. Masks, reasons for rejection, partial loops and timing stay private.

**Recovery** decodes the profile's intervals from the transmitted $z$, rejects gaps and unused codewords, and runs the standard verification checks on the recovered frame with the supplied $A$ in place of ExpandA($\rho$). The public algorithm has a fixed profile input. A forgery may choose any profile. Decode only canonical signatures, checking all standard bounds and hints. The verifier checks $C=H(\mu\parallel E(w'))$ with

$$
w'=\operatorname{UseHint}(h,Az-8192ct_1).
$$

**Games.** One honest key, up to $q_S$ adaptive classical signing requests and $q_H$ outside challenge-oracle queries. In the quantum version those hash queries may be in superposition. Signing calls are atomic and classical. Define $T=512q_S$ and $Q=q_H+1$, counting a possible final verification. Auxiliary-oracle calls are charged separately. The adversary has no advice correlated with the sampled oracle or key.

* **Key recovery** wins by outputting a vector $s$ with $\|s\|_\infty\le4$ and $\|t-As\|_\infty\le4$. Returning the actual $s_1$ suffices.
* **EUF-CMA** wins if recovery succeeds on a profile and signature whose decoded pair $m$ was never submitted to the signing oracle. Even failed requests count. Re-signing a queried message is outside this definition. There is no separate signing service under this key.

## 2. Exact identities, even with fixed hashes

**Lemma 1 (correctness and counting).** Fix the key, message and all functions. Each feasible signature has probability $S^{-n}$ in one attempt. Feasibility can be tested with $A,t$ and public information. Every honest success recovers the requested message and verifies.

**Proof.** A proposed $(C,z,h)$ fixes $c$ and forces the unique mask $y=z-cs_1$. If $z\in B_m$, this mask always lies in $Y_m$, including at the edges. None of these small coefficients wraps modulo $q$. Compute

$$
r=Az-ct=Ay-cs_2,\qquad r+ct_0=Az-8192ct_1.
$$

The low-bit guard places every coefficient strictly inside its rounding cell by enough margin that adding $cs_2$ leaves its high digit unchanged. Specifically, $|L(r)+cs_2|<\gamma$ coordinatewise. This also works in the cell that wraps around zero. Consequently $D(r)=D(Ay)$ and the required hash test uses $D(r)$ alone. Compute the other two guards and the exact required hint from $r,t_0,c$. These tests are necessary and sufficient, so each feasible triple has exactly one equiprobable source point. This argument never treats the real challenge as independent of the mask.

Under $\|v\|_\infty<\gamma$, adding $-v$ to $r+v$ crosses at most one cell boundary. If a boundary is crossed, the sign of the low part of $r+v$ selects that neighbor as in UseHint, with cyclic digits. Thus $w'=D(r)$ and verification succeeds. The target intervals are disjoint within a profile, giving exact payload recovery. $\square$

If there are $N$ feasible triples, set $p=N/S^n$. A given feasible triple returned at attempt $i\le512$ has probability $(1-p)^{i-1}S^{-n}$ and exhaustion has probability $(1-p)^{512}$. This statement holds after any history with fresh coins. It gives no efficient way to enumerate feasible triples. Conditioning standard signing on a very rare event would be an inadequate security reduction.

## 3. Exact simulation of an independent-challenge attempt

Change one thing for now. Draw the seed $C$ independently and uniformly, then write it at $x=\mu\parallel E(w)$ **only on success**, overwriting any current value. On rejection leave the oracle unchanged. This is an intermediate game. Sections 5–6 bound its distance from real signing.

**Lemma 2.** In this game the following simulator, given $A,t$ and public inputs, exactly reproduces the result, the attempt count and every change to the oracle.

1. Draw $n$ independent integers uniformly in $[0,S-1]$. If any is at least $W$, reject. Otherwise add these offsets to the corresponding lower endpoints of $B_m$ to get $z$.
2. Draw an independent 48-byte $C$, set $c=F(C)$, $r=Az-ct$, $v=ct_0$. Apply the low-bit, $v$ and hint-weight checks in section 1. Reject on failure.
3. On success set $H(\mu\parallel E(D(r)))=C$ and return $(C,z,h)$.

**Proof.** For each fixed seed and allowed $z$, exactly one original $y$ gives this $z$. Hence the joint mass of each pair $(C,z)$ inside the box is $2^{-384}S^{-n}$ in both procedures. The initial gate passes with probability $(W/S)^n$. This is the probability for the **box alone** in this intermediate game. Lemma 1 gives the same residual, programmed point and hint on a success. All rejected states have the same observable effect, including the first gate's failures. Equality of the single-attempt transition kernels implies equality through retries, caps and adaptive histories, also for an outside quantum state. $\square$

An implementation of the reduction keeps a classical override dictionary, with the newest entry winning. Outside queries use this dictionary over an independent base oracle. A reversible lookup, base-oracle computation and uncomputation suffice for superposition queries, using at most two base queries per outside call. A signing attempt never queries the base $H$ in the simulator. The dictionary has at most $q_S$ entries. Sampling finite uniform integers by independent fair bits takes expected polynomial time. No step searches for a payload or waits for an uncapped signature.

## 4. A point-mass bound uniform over messages

[Lean verification](../proofs/README.md#how-often-can-a-commitment-occur) covers the strict numerical bound in this section for uniform expanded matrices. The `expandedPointMass` theorem enumerates matrices in NTT coordinates and offsets in coefficient coordinates. The [intervalPointMass theorem](../proofs/Translation.lean) applies the bound directly to the shifted input masks. It allows separate interval endpoints, target and profile for each matrix. Both results concern the draw before rejection.

**Lemma 3.** Let $\epsilon(A)=\max_{m,w}\Pr_{y\gets Y_m}[D(Ay)=w]$ where the draw is uniform **before** rejection. With $p_0=(4\gamma+1)/q$,

$$
\mathbb E_A\epsilon(A)\le
e=\sqrt{3\left(p_0^6+175089^{-5}\right)^{256}} < 2^{-2303}.
$$

**Proof.** For two independent masks in a fixed box let $\Delta=y-y'$. Translation cancels, so its law depends only on $b$. Equal high digits imply that every centered coefficient of $A\Delta$ has absolute value at most $2\gamma$. The widest rounding cell has $2\gamma+1$ consecutive residues on the circle. Write $D_b(A)$ for this proximity probability. Each point mass squared is at most the collision probability and hence at most $D_b(A)$. Thus $\epsilon(A)^2\le D_1(A)+D_2(A)+D_6(A)$ even if $m$ is chosen after seeing $A$.

Each coefficient of $\Delta$ has maximum atom $1/S$ modulo $q$, independently across coefficients. In the invertible number theoretic transform (NTT), fix $d$ positions at which all five polynomials vanish. Per polynomial the corresponding $d$ linear constraints have rank $d$. Fixing nonpivot variables determines the pivot variables. Independence gives probability at most $S^{-5d}$ for these simultaneous zeros.

Now fix a difference with **exactly** those common zeros. For each uniform row of $A$, multiplication in the NTT gives independent uniform coordinates at the other $256-d$ positions. Transforming back gives a uniform vector on a subspace of dimension $256-d$. Project onto $256-d$ coefficient coordinates of full rank. The proximity event in these coordinates has probability $p_0^{256-d}$. Requiring the other coordinates cannot increase it. Six rows are independent. Summing over exact zero sets, bounded by their prescribed-zero probabilities, gives

$$
\mathbb E_A D_b(A)\le
\sum_{d=0}^{256}\binom{256}{d} S^{-5d}p_0^{6(256-d)}
=(p_0^6+S^{-5})^{256}.
$$

Use the smallest width for all three profiles and Jensen's inequality. This is an average over setup of a worst-case conditional bound. It is not a claim about the entropy of a particular random generator. $\square$

## 5. The simulation theorem and its classical proof

**Machine verification.** [Theorem1.lean](../proofs/Theorem1.lean) proves the classical probability bound below for the [expanded model](../proofs/README.md#adaptive-classical-simulation). It covers adaptive signing requests, visible attempt counts, exhaustion and final verification. The simulator receives the full $t$. Quantum queries, efficiency, byte-level implementation and the subsequent security reductions are outside this theorem.

**Theorem 1.** For either win test in section 1, replacing the real signing oracle by the simulator of section 3 changes the probability by at most $\Delta_{\rm sim}$. The following bounds suffice, each capped at one. Use $J=4(Q+T+1)$.

$$
\begin{aligned}
\Delta_{\rm classical}&=T(2Q+T)e,\\
\Delta_{\rm quantum}&=T\left(\sqrt{Je}+\tfrac12 Je+2J\sqrt e\right).
\end{aligned}
$$

More generally this bounds any final binary test with the indicated query budget, even one using the key for scoring. It compares outside views with bounded oracle access. Disclosing the entire final oracle table is excluded. The simulation is efficient given $A,t$. The hybrid proofs themselves may know the key.

**Hybrid order.** Fix $A$. Number attempts globally in execution order, including retries. Let $G_i$ use real signing for the first $i$ attempts and the independent-seed, success-only writes of section 3 thereafter. Thus $G_T$ is real and $G_0$ is simulated by Lemma 2. The first $i-1$ attempts in a comparison of $G_i$ and $G_{i-1}$ have made **no writes**. The later attempts need **no reads** of the base challenge oracle to sign. This asymmetry is the reason to switch from the last attempt backwards.

If attempt $i$ is reached, put $x=\mu\parallel E(D(Ay))$. Insert an intermediate game $I_i$ that draws an independent seed $C$, overwrites the oracle at $x$ with $C$ even on rejection, and uses that seed for attempt $i$. Later success writes take precedence. If the slot is absent, the three games agree.

**First change, $G_i$ to $I_i$.** In the classical model lazy sampling gives identical behavior unless $x$ was already queried. At most $Q+T$ prior queries, including private signer reads, have occurred. Conditional on the prefix, the fresh draw for the requested message hits their set with probability at most $(Q+T)\epsilon(A)$. This bound is uniform over prefix choices.

**Second change, $I_i$ to $G_{i-1}$.** Couple the same fresh $y,C$ in both games. The seed can be used locally without changing the base oracle. On acceptance both games keep the write. On rejection compare a continuation using the changed base with one using the unchanged base.

Fix the prefix, the original base function and other public functions. Consider a reference continuation in which this slot is forced to reject, its private attempt data are discarded, and its write is omitted. It starts with the correct retry count, even at the cap. Its future outside queries, including final verification, do not depend on this $y,C$. On actual rejection this is exactly the unchanged-base path. Until a query reaches $x$, it also agrees with the changed-base path. Subsequent signing writes are computed from fresh coins and never read the base. An upper bound on the difference is therefore the probability of **both** rejection and a hit by one of at most $Q$ reference queries. Drop the rejection indicator before averaging to bound it by $Q\epsilon(A)$. Conditioning the mask distribution on rejection first would not justify that estimate.

Sum over $T$ slots and average over $A$. No independence between the eventual accepted commitment and earlier rejections has been assumed. In particular there is no division by an acceptance or rejection probability. $\square$

## 6. Quantum-query argument for Theorem 1

**Formal result.** [QuantumCertificate.lean](../proofs/QuantumCertificate.lean) checks both directions of an alternative [adaptive signing bound](quantum-simulation.md) with classical requests and quantum challenge reads. The following proof uses a distinct, tighter paper estimate.

This extension allows quantum queries to the challenge hash, with classical signing and classical outputs. Use the same games as in section 5. It draws on [Grilo et al., Theorem 1 and Figure 2](https://arxiv.org/pdf/2010.15103#page=7) and the proof issues identified by [Barbosa et al., sections 4.2–4.3](https://ir.cwi.nl/pub/33405/33405.pdf). We do not invoke a whole Fiat–Shamir-with-aborts theorem on a protocol whose commitment law depends on the message.

**First change.** Apply the adaptive reprogramming theorem once per adjacent comparison, with **one** reprogramming instruction per distinguisher. Its original oracle is $H$. Run the real prefix using that oracle. At the selected slot submit the classical joint distribution which draws $y$ from $Y_m$ and returns position $x$ and side information $y$. The distribution may depend on the current classical request. It uses fresh coins with public data fixed and never calls $H$. Its marginal maximum atom is at most $\epsilon(A)$ for every possible request. Read the resulting oracle at $x$ for the challenge and run the checks. The two reprogramming games produce exactly $G_i$ and $I_i$, respectively. The remaining independent-seed signer keeps success writes in a local overlay. If the slot is absent, submit a dummy instruction after fixing the result, using any admissible message distribution and ignoring the reply.

The total number of underlying queries, including the prefix, the selected read, dictionary access for outside queries and final verification, is bounded by $J$. To fix the query schedule around the instruction, allow $2(Q+T+1)$ calls on each side. Pad each side as needed with queries using a uniform superposition in the XOR answer register, which is invariant under the oracle. The real prefix has at most $Q+T$ reads. The suffix uses one selected read and at most $2Q$ calls for the remaining outside queries. In particular, the adaptive reprogramming bound is at most $\sqrt{J\epsilon(A)}+J\epsilon(A)/2$.

**Second change.** This time the fresh seed $C$ is independent and used locally in both games. An oracle write can be represented by an overlay, leaving the original function untouched. Fix the original classical function, auxiliary functions and classical prefix just before sampling $y$. The outside state may depend on the function and prefix. It is independent of this attempt's fresh coins. On success the two continuations coincide. On rejection neither continuation receives any of these coins as input. One has base $H$, the other $H[x\leftarrow C]$.

Use the **forced-reject, unchanged-base** reference of section 5. Purify its remaining computation, deferring measurements into work registers, and pad to at most $J$ oracle slots. This includes coherent simulation of later success overlays. Write $|\psi_j\rangle$ for the state just before base query $j$ along this reference computation and $\Pi_x$ for the projector onto an active query at $x$. For fixed $x,C$ the distinguishing gap between the two forced continuations is at most

$$
2\sum_{j=1}^{J}\|\Pi_x|\psi_j\rangle\|_2.
$$

Indeed, telescope the products of query and computation unitaries with the original prefix on the right and changed suffix on the left. Each query difference vanishes outside $x$ and has operator norm at most two. Euclidean distance of purifications bounds the difference in any final event probability. This argument uses the reference states, never states that have already seen the changed base.

Multiply by the actual rejection indicator and then discard that indicator in the nonnegative bound. The reference states do not depend on $y,C$. For each $j$,

$$
\mathbb E_y \|\Pi_x|\psi_j\rangle\|_2^2
=\sum_a\Pr[x=a]\|\Pi_a|\psi_j\rangle\|_2^2
\le\epsilon(A).
$$

Cauchy–Schwarz gives at most $2J\sqrt{\epsilon(A)}$ per slot. The same reasoning applies to mixed prefix states by purification or averaging. Conditioning on the original function in this second change is legitimate because both games use the same prefix and a fresh local seed. No such conditioning is used to assert freshness in the first change.

The triangle inequality over slots and concavity of the square root over $A$ give the quantum bound. $\square$

## 7. From simulation to key recovery and forgery bounds

Write $D_{\rm MLWE}$ for the absolute distinguishing advantage between $(A,As_1+s_2)$ and $(A,t)$ for independent uniform $t\in R^6$, with the dimensions and small coefficients of section 1. Each bound below uses the particular distinguisher constructed for its win event. All auxiliary oracles are independent of the MLWE input. Use the appropriate $\Delta_{\rm sim}$ from Theorem 1.

**Theorem 2 (key recovery).**

$$
\Pr[\text{key recovery}]\le
\Delta_{\rm sim}+D_{\rm MLWE}+\frac{9^{2816}}{8380417^{1536}}.
$$

**Proof.** Simulate signing using the supplied full $t$. Give the adversary its public inputs and check its candidate $s$ using $t$. This entire experiment after simulation needs no short secrets. Replacing $t$ with uniform costs exactly the advantage of the MLWE distinguisher that returns the test result. For each fixed $A$, the $9^{11\cdot256}$ small pairs have at most that many distinct images among the $q^{6\cdot256}$ possible values of $t$. Thus a uniform $t$ admits even one small witness with probability at most the displayed fraction, regardless of computation. $\square$

The last term is below $2^{-26399}$. It is a counting term, not a security rating. This argument covers exact recovery of $s_1$ and any equivalent short witness for the full relation. It supplies no bound for predicting arbitrary individual key bits.

[Lean verifies the classical inequality](../proofs/README.md#classical-key-recovery) for the expanded-key experiment. The formal strategy can see even the full $t$. The proof derives the advantage term from one public decision experiment. Bounding that advantage computationally and verifying the running time remain open.

**Define the seed-based self-target game.** Give an algorithm a uniform $B\in R^{6\times6}$ and access to the unchanged $H$ and auxiliary functions. It chooses a 64-byte $\mu$, a valid high-digit vector $w$, and a short vector $(u,z,c)\in R^6\times R^5\times R$. It wins when

$$
[\,I_6\mid B\,]\,(u,z,c)^\top=\alpha w,\qquad
c=F(H(\mu\parallel E(w))),\qquad
\|(u,z,c)\|_\infty\le724481.
$$

Here block vectors are concatenated as a single column. Write $P_{\rm ST}$ for the success probability of the solver below. This is a particular SelfTargetMSIS variant. Its challenge interface exposes 48-byte seeds. Assuming hardness for an oracle that only returns sparse polynomials does not by itself settle this variant. With query-only access to two independent ideal functions, the [classical seed comparison](security-budget.md#a-direct-alternative-with-visible-seeds) gives a conditional transfer with an explicit extra term.

**Theorem 3 (fresh-message forgery).** Let $P_{\rm coll}$ denote success in producing two distinct inputs with equal $G$ digest, with the same independent oracles. Then

$$
\Pr[\text{EUF-CMA win}]
\le\Delta_{\rm sim}+D_{\rm MLWE}+P_{\rm coll}+P_{\rm ST}.
$$

**Proof.** Apply Theorem 1 with final verification included. Replace $t$ by uniform in this simulated experiment, paying the stated MLWE advantage. Lemma 2 was needed only for real keys. With uniform $t$ simply execute its code as written, including caps and failures. Split a uniform $B$ as $[A\mid -t]$ to obtain this input distribution.

For a winning forgery, if the new message digest equals that of any signing request then the two different framed inputs give the collision. A collision finder can run the uniform experiment and output such a pair. Otherwise, the final challenge input has a different digest prefix from every programmed point. The verifier's successful test therefore holds under the **unchanged** base oracle even though the adversary could query an overlay in superposition. This is why the definition requires a fresh framed message.

Let $r'=Az-8192ct_1$, $w=\operatorname{UseHint}(h,r')$ and $d=\operatorname{center}(\alpha w-r')$. By the verification rule, $\|d\|_\infty\le\alpha+1$. An unhinted coefficient contributes at most $\gamma$. A hint moves one digit in the direction of the low part, with a possible one-unit correction since $16\alpha=q-1$. This bound also covers a malformed choice of hint bits that still passes verification. Set $u=d+ct_0$. Then

$$
u+Az-ct=\alpha w,\qquad
\|u\|_\infty\le523777+49\cdot4096=724481.
$$

This is the verification identity in [the Dilithium specification, section 6.2.1, equations (9)–(10)](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf#page=25). The verifier also ensures $\|z\|_\infty\le524091$ and $c$ has signed weight 49. The solver returns $\bot$ on a loss or a signed-digest collision. Otherwise it emits this tuple and wins the stated game. There is no need for a forged signature to satisfy the signer's additional rejection checks. $\square$

[Lean verifies the classical probability inequality](../proofs/README.md#classical-fresh-message-forgery) in the expanded-key model with framed symbols and mathematical signatures. It checks the two outcomes against independent winning predicates and proves that their counts sum to the uniform experiment's winning count. The implementation and resource estimates below remain outside this result. Section 8 has a separate classical proof.

The reductions run the adversary once, plus at most $T$ simulated attempts, message bookkeeping, public arithmetic and at most $2Q$ base challenge queries via the dictionary. These are reductions relative to the indicated oracles. For a key known only through the original compressed encoding, an adversary in this model can ignore $t$.

### 7.1. Direct polynomial oracle

**Classical corollary of Theorem 3.** Suppose $H$ and $F$ are independent uniformly random functions. Access to both is by ordinary queries, with no prior correlated advice. Reserve $Q=q_H+1$ base reads and $f$ separate expansion calls including all simulation and verification costs. For example $q_F+512q_S+1$ slots suffice for $q_F$ outside expansions. For the restricted expanded-key game,

$$
\Pr[\text{EUF-CMA win}]
\le T(2Q+T)2^{-2303} + D_{\rm MLWE} + P_{\rm coll}
+ P_{\rm poly}+\frac{Qf+Q(Q-1)/2}{2^{384}}.
$$

Here $P_{\rm poly}$ is the success of a single-run solver under an independent uniform polynomial oracle $J$. It submits a short vector as in §7 with $c=J(\mu,[I_6\mid B](u,z,c)^\top)$. The norm bound stays at 724481. A seed oracle reply at a new input can be assigned that oracle's polynomial unless the chosen seed already has an expansion. The last term accounts for all such assignments that could conflict. It counts a repeated input consistently.

[Lean verifies this substitution](../proofs/README.md#direct-classical-forgery-bound), including the strategy translation, the verifier's final base read and the full-table probability comparison. The [security assessment](security-budget.md#a-direct-alternative-with-visible-seeds) gives the argument, query budgets and remaining hardness assumptions. Section 8 is an alternative for bounding the same term in Theorem 3. Its replay loss does not add to this bound.

### 7.2. Comparison with the ordinary verifier

For a strategy and digest using only the public key, the noncollision score can instead be linked to ordinary verification on an explicit frame. [The comparison proof](ordinary-comparison.md) replaces the self-target term with success of a key-only ordinary reader and another MLWE comparison. It also combines both MLWE comparisons into one randomized decision experiment. The reader runs once with a fixed synthetic lift of the public column and retains the submitted signature. It does not call an ordinary signing service. Without signing requests the comparison is exact for fixed functions.

## 8. Classical alternative with an ordinary module kernel problem

There is a second endpoint for **classical** algorithms with classical random-oracle access. Give the solver a uniform $B$ as above and ask for a nonzero vector in the kernel of $[I_6\mid B]$ with infinity norm at most $1{,}448{,}962$. Call its success probability $P_{\rm SIS}$. This defines precisely the systematic Module-SIS instance used here.

Let $\kappa=\Pr[F(C)=F(C')]$ for two independent uniform seeds using the same map, averaging over that map if random. In Theorem 3 one may replace $P_{\rm ST}$ by

$$
\min\{1,\sqrt{Q P_{\rm SIS}+Q^2\kappa}\}.
$$

**Proof.** Use the particular self-target solver constructed above, forwarding only non-overridden classical challenge queries to a lazy table. Include an explicit final lookup of the winning input under the base function. There are at most $Q$ distinct base queries. Number first-time base queries in order. Record the index of the winning input, reusing its index if already present. Fix the matrix, independent auxiliary functions, and all classical random tapes except the stream of fresh base answers. Pad the answer stream to $Q$.

For index $i$, condition on that fixed data and the answer prefix of length $i-1$. Let $p_i$ be the conditional probability of winning with index $i$, zero if it cannot be reached. Run once and, on success at $i$, replay with identical prefix and independent answers starting at $i$. Since the input to query $i$ is fixed by the prefix, two wins at that index have the same $\mu,w$. Their joint probability summed over indices is

$$
\sum_i\mathbb E[p_i^2]\ge
\frac{(\sum_i\mathbb E[p_i])^2}{Q}=\frac{P_{\rm ST}^2}{Q}.
$$

To handle selection of $i$ based on the first run, imagine pre-drawing the two independent streams. The probability that any corresponding pair has equal $F$ images is at most $Q\kappa$, by a union bound before selecting the index. Outside this event, subtracting the two short vectors cancels the right-hand side, gives a nonzero last component and at most doubles the norm. Thus $P_{\rm SIS}\ge P_{\rm ST}^2/Q-Q\kappa$. The solver uses at most two runs. Classical auxiliary random functions can be shared via lazy tables. This replay makes no claim for quantum adversaries. $\square$

If $F$ is an independent uniform function to the signed weight-49 set, then

$$
\kappa=2^{-384}+\frac{1-2^{-384}}{2^{49}\binom{256}{49}}.
$$

The first term accounts for identical seeds. This evaluation is conditional on the model for $F$. Neither it nor a concrete hardness estimate for the kernel problem is automatic for deployed code.

[Lean verifies the classical forking bound and its substitution into Theorem 3](../proofs/README.md#classical-forking). The formal replay keeps replies before the first visit to the selected input and draws the remaining replies from a second independent table. It counts even an ignored base read at an overridden point within $Q$. The proof uses exact counts and leaves running time open. The separate ideal expansion calculation assumes a uniform function table and a faithful representation of signed words as polynomials.

### 8.1. Charging only the selected collision

Define $p_*(F)=\max_c\Pr_C[F(C)=c]$ for a uniform seed $C$, with equality measured on polynomials. The maximum is taken **after** fixing $F$. Write $\bar p_*=\mathbb E_F[p_*(F)]$, or simply $p_*(F)$ for a fixed map. The same classical solver gives a second replacement for $P_{\rm ST}$ in Theorem 3,

$$
\min\{1,\ Q\bar p_*+\sqrt{Q P_{\rm SIS}}\}.
$$

**Proof.** Fix the matrix, auxiliary functions and all shared tapes. Let $w$ and $s$ be the respective conditional success probabilities of the self-target and kernel solvers. The joint probability of winning twice at the same selected input is at least $w^2/Q$ by the first-visit argument above.

Now fix the entire first run. A loss contributes nothing. After a win at $x$ with seed $v$, the new reply at $x$ is independent and uniform. Before testing whether replay wins, the probability it gives the same polynomial is $\Pr_C[F(C)=F(v)]\le p_*(F)$. This step permits arbitrary bias in the selected $v$. The probability of a first win and a repeated polynomial is at most $w p_*(F)$. Subtraction succeeds on every remaining joint win, hence

$$
w^2 \le Qs + Qw p_*(F),\qquad
\max(0,w-Qp_*(F))^2 \le Qs.
$$

Average the positive excess over shared settings and apply Cauchy–Schwarz. This gives the stated bound even if the strategy depends on $F$. The reasoning follows the selected-index step of [Bellare and Neven, Lemma 1](https://cseweb.ucsd.edu/~mihir/papers/multisignatures.pdf#page=4), accounting here for many seeds mapping to the same challenge polynomial. $\square$

One cannot generally substitute $\kappa$ for $\bar p_*$. For a three-seed map with fibers of sizes two and one, a strategy that wins exactly on the common output has success $2/3$ at one query. There are no joint wins with distinct polynomials, yet $\kappa=5/9$. The [Lean checks](../proofs/TightChecks.lean) include this case.

### 8.2. Ideal uniform expansion

Let $M=2^{384}$ and $D=2^{49}\binom{256}{49}$. Assume the expansion is a uniform random function from $M$ seeds to $D$ signed words, shared by both runs. Drawing the function uniformly does not make each individual function balanced. Under this assumption [Lean proves](../proofs/IdealFork.lean)

$$
\bar p_*\le \frac{1+2^{-22}}{D}<2^{-225}.
$$

**Proof.** Fix an output with seed count $B$ and put $Z=DB-M$. Forcing one table cell to that output and summing over cells gives

$$
\mathbb E[Z g(Z)]=\mathbb E[(M-B)(g(Z+D)-g(Z))].
$$

With $g(z)=z$ this bounds $\mathbb E[Z^2]$ by $MD$. With $g(z)=z^3$, use $(z+D)^3-z^3\le D(5z^2+3D^2)$ and $D\le M$ to obtain $\mathbb E[Z^4]\le 8M^2D^2$. The fourth power of the largest positive deviation is bounded by the sum over the $D$ outputs. Applying Cauchy–Schwarz twice and using $8D^3(2^{22})^4\le M^2$ gives the result. $\square$

This lowers the ideal expansion contribution from $Q\sqrt{\kappa}$ in the earlier estimate to at most $Q(1+2^{-22})/D$. At $Q=2^{32}$ the latter is below $2^{-193}$. The term $\sqrt{Q P_{\rm SIS}}$ remains, along with the other terms of Theorem 3. Neither the numerical estimate for uniform functions nor a computational hardness estimate follows for the implementation from this proof.

See the [128-bit security assessment](security-budget.md) for the exact Module-SIS parameters, separate probability and work targets, and the remaining computational assumptions. The published doubled-norm estimate alone cannot establish a 128-bit claim.

## 9. Boundaries of the claim

* **Exact source versus model.** Section 2 applies to the ideal arithmetic of the interval checks for fixed functions. Sections 3–8 idealize the challenge hash. Even the classical proof programs that oracle. The prototype uses concrete SHAKE, seed-based key expansion and an operating-system random generator. The uniform-matrix average in section 4 cannot be inferred from the length of a public seed. The [seeded-model appendix](seeded-model.md) accounts for key expansion and finite draws under extra ideal-oracle assumptions. Replacing concrete primitives by ideal ones remains an assumption.
* **Oracle separation.** In the three profiles the SHAKE256 inputs for key material, challenge expansion, secret expansion, message digest, commitment hash and public-key hash have lengths 34, 48, 66, 263, 423 or 516, 832 and 1952 bytes, respectively. Different lengths are distinct inputs to an ideal XOF. The model treats the 832-byte role separately. Other protocols under the same key or additional input formats require new analysis.
* **Failure and leakage.** The 512-attempt failure is modeled and can be visible. We give no availability bound for all keys and messages. The appendix treats extra buffer failures separately. Reuse of randomness, faults, elapsed time, memory access, per-coefficient aborts and disclosure of rejected samples are outside the model. The JavaScript test driver uses variable-time branches and floating-point storage. Its masks lack the standard hedged derivation.
* **Other goals.** This does not address strong unforgeability, multi-user or cross-protocol use, confidentiality, anonymity, trust in the public key or formal standards compliance. The payload is public. The proof does not assign the implementation a post-quantum security level.

## 10. Reproduction and review

Run `sh proofs/check.sh` with Lean 4.22.0 for the [machine-checked claims and explicit hypotheses](../proofs/README.md).

Run `python tests/proof_checks.py` from the project root with Python 3.11 or newer. The independent checks cover the numeric bounds, coefficient intervals, rounding, hint error and an exhaustively enumerated small analogue, including an example where the fresh-seed game differs from fixed-hash signing. They check pieces of the argument. They do not mechanically verify the reductions.

The [earlier assessment](ML-DSA-interval-security.pdf) and [measurement archive](../tests/evidence/README.md) document the original experiment. This note develops the simulation question left open there. The statistical samples are not premises in these proofs.

High-priority review questions are whether the single-slot hybrid fully accounts for rejected attempts under quantum access, how tight the classical Module-SIS bound is at the proposed parameters, and whether the ideal-stream coupling in the appendix covers the oracle interfaces required in practice. A model change should be accompanied by a new bound.

### Sources and relationship to prior work

1. [NIST FIPS 204, Module-Lattice-Based Digital Signature Standard](https://doi.org/10.6028/NIST.FIPS.204). Parameters, signing checks, verification, hint operations and key encoding.
2. [Devevey et al., On Rejection Sampling in Lyubashevsky’s Signature Scheme, appendix C.1](https://eprint.iacr.org/2022/1249). The underlying uniform-box containment argument.
3. [Grilo, Hövelmanns, Hülsing and Majenz, Tight Adaptive Reprogramming in the QROM, Theorem 1](https://arxiv.org/abs/2010.15103). Reprogramming with adaptively chosen distributions and side information.
4. [Barbosa et al., Fixing and Mechanizing the Security Proof of Fiat-Shamir with Aborts and Dilithium](https://ir.cwi.nl/pub/33405/33405.pdf). In particular sections 4 and 6. The message-invariance in their Proposition 1 is not assumed here. The forced-rejection comparison in sections 5 and 6 requires its own review.
5. [CRYSTALS-Dilithium, round 3 specification, section 6.2.1](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf). Verification algebra only. The proof above does not rely on its earlier signing simulation.
6. [Bellare and Neven, Multi-Signatures in the Plain Public-Key Model and a General Forking Lemma, Lemma 1](https://cseweb.ucsd.edu/~mihir/papers/multisignatures.pdf#page=4). Charging a repeated reply at the winning index.
