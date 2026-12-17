# What would a quantum forgery imply?

**Scope of the result.** Lean verifies the [expanded-key comparison](quantum-forgery.md) and the [ideal seeded comparison](seeded-proof.md) with separate function roles, a combined read cap, explicit $C$ and $\delta\le2^{-918}$. The [typed stream extension](stream-interface.md) additionally checks mixed queries, conditional prefixes, finite aborts and adaptive challenge overflow. The [wire proof](wire-proof.md) transfers the result to arbitrary raw input queries. Its counters differ from the broader argument below. With classical signing requests and quantum access to ideal functions, the proposed comparison for a single key is

$$
P_{\rm LP}\le P_{\rm ord}+2D+C+\delta+B+K.
$$

Here $P_{\rm ord}$ is the success of a constructed ordinary ML-DSA-65 forger with access to the public key and **zero signing calls**. $D$ is the advantage of a particular decisional Module-LWE test. $C$ accounts for digest collisions, $\delta$ for signing simulation, $B$ for finite draws and $K$ for ideal seeded key expansion. The game uses canonical, fixed-size frames from the [33-profile analysis](wide-profiles.md). All choices of later frames and trial counts can depend on earlier classical replies. This note concerns previously unissued pairs of frame and reconstructed commitment, with generic rejection. See the [strong comparison](strong-comparison.md) for all new valid packets. [Production assessment](production.md) discusses the remaining gaps.

We use the [original experiment](security-proof.md#1-model-and-security-games), including its auxiliary oracles. Use disjoint input domains for the ideal XOF roles. Fix a finite maximum input and output size for each experiment. Provide consistent prefixes for repeated calls. Count all controlled invocations, including those made while answering superpositions across roles. No advice correlated with sampled tables or hidden setup data is available.

## 1. A hidden change to an oracle

Suppose a circuit starts in the same state for each possible hidden address $x$. It uses at most $q$ queries to an oracle, padded to a fixed number. In the changed computation the oracle differs on a single block indexed by $x$. Distinct blocks occupy orthogonal address subspaces. The replacement value in a block may be arbitrary. All other gates and the final binary test are common. The circuit receives no separate copy of $x$. For any weights $0\le w_x\le p$ we have

$$
\left|\sum_x w_x\big(\Pr[1\mid\mathrm{base}]-\Pr[1\mid\mathrm{change\ at\ }x]\big)\right|\le 4q^2p.
$$

In particular the uniform hidden-address bound is $4q^2/N$ for $N$ candidate addresses. The change can cover an entire prefix, including multiple possible suffixes. The final test being common is essential. **This is not the bound for a reprogramming that announces its address.**

### Proof

Purify the computation, deferring measurements and including the classical records. Let $a$ be the reference state just before a query and $b_x$ the state on the changed path. Write $U,V_x$ for the next reference and changed operations. Use the real part of the inner product. At the query, input and output projections onto the changed block are $P_x,R_x$. For a standard XOR query these are the address projections. For gates $L$ before and $M$ after a query with address projection $P$, use $L^\dagger P L$ at input and $M P M^\dagger$ at output. Any final common operation can be absorbed in the measurement. For unitary gates these preserve orthogonality, so the projection energies sum to at most the input energy. In particular

$$
\langle v,(U-V_x)a\rangle=\langle R_x v,(U-V_x)P_x a\rangle
\le \|R_xv\|^2+\|P_xa\|^2 .
$$

The inequality uses the triangle inequality for the two inner products and $2ab\le a^2+b^2$. Inactive controls have no difference. For each query number $j$ let $F_j(v_x)=\sum_x\langle v_x,a_j-b_{j,x}\rangle$. It is zero initially.

* If $\sum_x\|v_x\|^2\le1$, pull $v_x$ back through $V_x^\dagger$. The pulled-back family still satisfies that bound. The local difference on the reference state costs at most two in total. Induction gives $F_j(v_x)\le2j$.
* For a common $v$ of norm at most one, first pull back through $U^\dagger$. The correction is the sum of two families $V_x^\dagger R_xv$ and $-U^\dagger R_xv$. Each family costs at most $2j$ by the preceding result. The local difference still costs at most two. Thus the common bound grows by $4j+2$ from query $j$ to $j+1$, giving $F_q(v)\le 2q^2$.
* Write the success probability on state $a$ as $\|Ea\|^2$ for a contraction $E$. The difference from $\|Eb_x\|^2$ is at most $2\langle E^\dagger E a,a-b_x\rangle$. The common bound gives $4q^2$ on the sum. To handle weights, replace the changed gates by ordinary ones for addresses whose contribution is negative. Apply the sum bound and multiply by $p$. The complementary event gives the reverse inequality for normalized computations.

[HiddenQuery.lean](../proofs/HiddenQuery.lean) proves the one-sided sum result over an ordered scalar ring with explicit assumptions on inner products, contractions, adjoints and projections. [HiddenWeights.lean](../proofs/HiddenWeights.lean) proves the weighted form. [QuantumOracle.lean](../proofs/QuantumOracle.lean) constructs the projections and operations in finite coordinates and proves both signs using complementary outcomes and equal energies. The input energy is at most one. Between calls it allows common gates with an adjoint, energy preservation and a right inverse. The oracle is an address-preserving involution agreeing with the original off the selected block. Controlled XOR is one such permutation. A final common unitary can be counted as one extra call with identity oracle. Real and imaginary parts can use separate coordinates. Purification, that representation of complex gates and compilation of a full adaptive strategy into these calls remain paper steps.

## 2. Removing the hidden setup entries

[SeedAdaptive.lean](../proofs/SeedAdaptive.lean) proves the one-sided bound needed here directly for adaptive measured strategies in the ideal table model. [SeedTransfer.lean](../proofs/SeedTransfer.lean) applies it twice, keeping the public matrix override. Each setup node queries one role, and the Lean cap counts setup nodes together with external challenge reads. The argument for raw streams below requires additional interface work.

Use the [seeded experiment](seeded-model.md#ideal-key-generation), including the public matrix override. Draw key material independently, then program the root at $\xi$ and the short-vector streams at $\rho'$ as in that experiment. The signer uses precomputed data and independent masks. Let $k$ bound the number of outside calls touching these roles, including controlled calls.

1. Remove the root override **first**. Fix everything except $\xi$, including the original tables, $\rho'$, the short-vector override and all actual key data. The only remaining dependence on $\xi$ is at one of $2^{256}$ root addresses.
2. With the root override absent, remove the short-vector override. Now $\rho'$ is independent of the reference circuit. All eleven streams sharing that prefix form one block among $2^{512}$. For the raw ideal streams use independent conditional sampling coins indexed by possible prefixes as in the appendix. Only the selected block changes.

For each comparison the final score uses the sampled key data, never the removed address. The previous argument also covers a circuit that later learns about the address through its own queries. Sum the two gaps to obtain

$$
K\le\min\{1,4k^2(2^{-256}+2^{-512})\}.
$$

At $k=2^{64}$ this changes the earlier upper bound of about $2^{-63}$ to slightly above $2^{-126}$. It still exceeds $2^{-128}$. In both steps, sample the ideal underlying tables first and keep their values fixed while averaging over the hidden prefix. Retain the public matrix replacement throughout. This reasoning requires hidden, fresh key-generation inputs. Publishing them later, deriving masks from them without further analysis, or giving the adversary correlated advice could invalidate the comparison.

## 3. Quantum signing simulation

**Machine-checked result for the full signing game.** A [direct induction over finite adaptive trees](quantum-simulation.md) now proves a two-sided bound for all signing attempts in the expanded model, including intermediate measurements and oracle writes. With $N=1+Q+T$ the bound is $T(1/s+8sN^2e)$ for any $s>0$, where $e=2^{-2301}$. Under the caps of §5, $s=2^{1023}$ gives at most $2^{-918}$. The induction combines both outcomes of the table swap in the same step. It bypasses the need to compile each history to separate prefix and continuation circuits.

The following earlier argument retains the tighter paper estimate and the separate one-step results. It also discusses a buffer-failure test that can see a private seed. The original adaptive signing theorem only exposes the signature or generic rejection. [StreamMonitor](../proofs/StreamMonitor.lean) separately encodes the event test and proves its correspondence to stopping on the first bad seed.

Use $Q$ for outside challenge-seed oracle reads including final verification and $T$ for all trial slots across one key. Use $J=4(Q+T+1)$. The [joint peak result](../proofs/WideProfiles.lean) supplies $e=2^{-2301}$ as a strict upper bound on the setup-averaged peak, uniform in the choice of message and profile. Follow [§§5–6](security-proof.md#6-quantum-query-argument-for-theorem-1) in reverse attempt order.

**First change.** As in §6, for each fixed matrix apply [Grilo et al., Theorem 1 and Figure 2](https://arxiv.org/pdf/2010.15103#page=7) with one adaptive instruction. Its point is the digest and rounded commitment. Side information is the fresh mask. The distinguisher reads the challenge at that point. The address can be known to this distinguisher, so the hidden-address estimate is inapplicable here. This costs at most $\sqrt{Je}+Je/2$ on averaging over setup by concavity. Later simulated attempts read no base oracle and keep only success overrides. The fixed-length schedule includes dummy calls if the selected slot is absent.

**A separate Lean bound for the first change.** [QuantumAnnouncement.lean](../proofs/QuantumAnnouncement.lean) and [QuantumProgramming.lean](../proofs/QuantumProgramming.lean) give a less tight estimate without invoking the adaptive reprogramming theorem. They treat one adaptive instruction in the finite model of §1. The answer permutation at each basis vector depends on the current table value at its address. The prefix has a common initial state of energy at most one, shared mixing gates and a fixed schedule of $J$ reads. A final mixing gate can be included in a padded read with the identity response. Partition the state into classical branches $j$ by coordinate projections $P_j$. Each branch selects its own message, endpoints, digest and profile. A separate uniform draw $d$ selects $x=x(j,d)$ via `Wide.point`. The final contraction may depend on $j,d$ and the entire final table, including the value at $x$.

To compare the original table $H$ with a fresh write $H[x\gets v]$, expand the score as a sum over all $j,d,H,v$. Keep the subnormalized branch states. For **each fixed** $j,d$, swap $H(x)$ and $v$ in the programmed sum. This involution preserves the uniform measure on tables and seeds. It changes which table generated the prefix. The event and the table seen after the instruction are now identical in the two summands. This reindexing would be unjustified if we first conditioned on the observed branch and then assumed that the table remained uniform.

Write $a$ for the prefix state using $H$ and $b_x$ for the prefix using $H[x\gets v]$. The shared-vector estimate in §1 and equal energies give $\sum_x\|a-b_x\|^2\le 4J^2$. For any contraction $E$ and $s>0$, completing a square gives

$$
s(\|Eu\|^2-\|Ew\|^2)\le \|u\|^2+s^2\|u-w\|^2.
$$

Apply this with $u=P_ja$ and $w=P_jb_x$. The first term sums over branches to at most one per draw. For the second, each $x$ has probability at most the matrix-specific peak $p_A$ on every branch. Summing the squared projected distances over branches recovers the unprojected distance for that $x$. Thus the original acceptance probability minus the programmed one is bounded by $1/s+4sJ^2p_A$. The theorem `programmingAverage` applies the joint peak bound and clears denominators to give

$$
\Pr[\mathrm{original}]-\Pr[\mathrm{programmed}]\le 1/s+4sJ^2 e.
$$

This is a **one-sided** estimate, which is the direction used to upper-bound real success by simulated success plus loss. It also applies when the chosen event is a buffer failure. It covers a classical branch selected after coherent queries, followed by one fresh independent draw. This one-step result alone does not compose the histories. The direct induction above treats the future oracle updates and measurements explicitly.

**Second change.** Compare keeping the fresh write on rejection to discarding it. Condition on the original table, fixed classical prefix, auxiliary functions, and the fresh independent seed $c_0$. On acceptance the two paths agree. For each possible point $x$ give the forced-reject continuation weight

$$
w_x=\Pr_y[\text{point}=x\ \land\ \text{reject}\mid\text{fixed data},c_0].
$$

This is bounded by the unconditional fresh-mask peak for that matrix. The forced-reject circuit receives the generic result and the same retry count. It never receives $y$, $c_0$ or the programmed address. It can process future requests, successful overrides and coherent outside reads. Its two oracles differ only at $x$, so §1 gives at most $4J^2 e$ after averaging. The comparison uses a fixed environment for the weighted sum before taking an absolute value. Revealing why a trial failed would require a different argument.

[QuantumRejection.lean](../proofs/QuantumRejection.lean) checks this **second change for one slot**. The theorem `rejectedAverage` uses the mathematical predicate `Wide.honest` and sums over the full space of fresh offsets, counting zero on acceptance. It multiplies through by the matrix count, draw count and $2^{2301}$. It permits a separate message, seed, expansion function, initial state and continuation circuit for each matrix. For any one matrix the same circuit and final event must work for all draws. Its call count is padded to $J$. Supplying those circuits from the game, averaging over classical histories and seeds and composing the two changes over adaptive attempts remain outside the theorem.

Using the published estimate for the first change gives

$$
\delta\le T\left(\sqrt{Je}+Je/2+4J^2 e\right).
$$

Using the finite-circuit estimate for the first change gives the alternative budget $\delta_{\rm circuit}\le T(1/s + 4sJ^2 e + 4J^2 e)$. Either allocation assumes a valid embedding of every hybrid.

The [buffer coupling](seeded-model.md#finite-random-buffers) applies with a second copy of this charge for its overflow event test. The test stops immediately on a bad seed. Conditional on that seed its outcome is the same in the second change. Thus $B\le T(2^{-317}+2^{-325})+30\cdot2^{-586}+11\cdot2^{-285}+\delta$ under the appendix's ideal streams. All probabilities can be capped at one.

## 4. From simulated signatures to an ordinary forgery

[QuantumComparison.lean](../proofs/QuantumComparison.lean) verifies the comparison in this section for a uniform expanded matrix and a single independent challenge table. [QuantumSpecial.lean](../proofs/QuantumSpecial.lean) also treats independent finite auxiliary settings and proves exact forwarding without signing attempts. [QuantumCollision.lean](../proofs/QuantumCollision.lean) bounds the charged event by the success of a client returning two frames. The [ideal seeded theorem](seeded-proof.md) supplies the table-level coupling. The [stream comparison](../proofs/StreamComparison.lean) extends this to typed byte queries. [WireComparison](../proofs/WireComparison.lean) adds raw input classification and canonical payloads. Gate costs and the numerical collision estimate below remain separate obligations.

Use the [two tests in the classical comparison](ordinary-comparison.md#the-comparison). The strategy and digest see only the rounded key. The first test runs the full-column simulator and scores a forgery at a new pair, with structured and uniform scores $S,U$. The second keeps the rounded column, samples one compatible lift, and submits the same signature and frame to the ordinary verifier only if the digest and reconstructed commitment together miss all successful writes. Its scores are $P_{\rm ord},V$. It makes no signing calls to the ordinary challenger.

The lift is classical and fixed for the whole run. Under a uniform column it has exactly the conditional law of that column given its rounded value, including the end cells. Couple these columns, the underlying tables and all simulator randomness. Conditioned on a common classical history, the quantum operations between requests are identical, including a reversible lookup of the latest overrides in superposition. Thus the next classical result and conditional state have the same law. This comparison never copies a quantum strategy or observes its queries. At final submission the decoded word and signature are classical. The two verifiers agree at untouched inputs. On a winning match of both digest and commitment, the first test can output a pair of distinct frames with the same digest. Consequently $U=C+V$.

Choose the first test or the complement of the second with equal probability. The structured and uniform acceptance probabilities are $(1+S-P_{\rm ord})/2$ and $(1+U-V)/2$. Their absolute difference is $D$, giving $S\le P_{\rm ord}+2D+C$. This proves the proposed comparison after the preceding substitutions. The test runs one branch once. The proof uses no classical replay against a quantum adversary.

**Oracle access and cost.** The ordinary endpoint is an ideal seeded ML-DSA-65 key-only experiment with the same verifier roles. Use the public matrix at $\rho$. The reader needs independent reference answers for the hidden root and short-vector roles. One realization in an ideal XOF with arbitrary finite input lengths keeps every public verifier role unchanged and sends all other SHAKE256 inputs to an injective reserved namespace, for example by prefixing 2,000 zero bytes. For these fixed frames the longest protected SHAKE256 role has length 1,952 bytes. Apply the mapping to the entire complement, including inputs in the reserved namespace, to avoid aliasing. No ordinary verification or public matrix expansion uses those hidden roles. This realization requires the corresponding longer input budget. Alternatively supply independent ideal functions explicitly. For the MLWE test use the conditional public-matrix expansion from the appendix. These realizations cost coherent oracle routing and lookup. They provide no simulation of concrete SHAKE by programming it.

Each branch pays for the strategy, up to $T$ simulated trials and their auxiliary work, and up to $2Q$ base challenge calls by compute and uncompute. The reader also pays for the lift and final verification. Include memory and lookup costs for up to $T$ overrides and the history of successful verification points. The event-test hybrids can know the key. Neither the ordinary reader nor the MLWE decision test receives the short secrets.

**Digest charge.** In the independent ideal digest model let $r$ include every call to the 512-bit digest, including internal calls and any needed to produce the collision. Treat all other tables as independent. [Chung et al., Theorem 5.29](https://arxiv.org/pdf/2010.11658#page=21) bounds collision success for parallel queries. Embed a sequential algorithm in two lanes with a dummy second lane. Using $e_{\rm Euler}<3$, $\sqrt{10}<4$ and $\sqrt2<2$ gives the conservative bound $C\le4096(r+1)^3/2^{512}$. Count coherent routing costs, including uncomputation, in $r$. A fixed concrete digest needs a computational assumption instead.

## 5. Two different tests of the bound

[QuantumBudget.lean](../proofs/QuantumBudget.lean) and [exact Python checks](../tests/quantum_budget.py) check these allocations. In both rows $Q\le2^{125}$ and $T\le2^{104}$, hence $J\le2^{128}$, $\delta<2^{-981}$ and $B<2^{-212}$. With $s=2^{1021}$ the alternative gives $\delta_{\rm circuit}<2^{-916}$. Replacing **both** copies of $\delta$ leaves $B<2^{-212}$ and both total overhead bounds below unchanged. The Lean theorem `circuitBudget` verifies this arithmetic. The independently verified signing term $2^{-918}$ fits within that allocation. The theorem for signing does not itself bound the separate private buffer-failure experiment. Charge a superposition spanning several roles to every role it may touch.

| Outside hidden calls $k$ | Digest calls $r+1$ | Total $K+C+\delta+B$ | Implication |
| ---: | ---: | ---: | --- |
| $\le2^{60}$ | $\le2^{105}$ | $<2^{-133}$ | $P_{\rm ord},D\le2^{-131}$ would suffice for probability of a forgery at a new point below $2^{-128}$. |
| $\le2^{125}$ | $\le2^{126}$ | $<1/8$ | Success at least $1/2$ implies $P_{\rm ord}\ge1/4$ or $D\ge1/16$. |

The bounds address probabilities under query caps. They do not price any of the algorithms. At $k=2^{128}$ our hidden-term estimate alone becomes vacuous. No category or 128-bit work claim follows. The [production assessment](production.md) also accounts for the separate assumption needed for real mask generation.
