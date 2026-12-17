# Adaptive quantum signing simulation

**What changed.** Lean now compares the real signing interface and the simulator over an entire finite execution. This closes the adaptive signing step for the expanded-key model. The [quantum forgery proof](quantum-forgery.md) uses this result to construct an ordinary reader from a fresh-frame strategy.

## Statement

Use a uniform expanded matrix $A$, an independent uniform table $H$ mapping a digest and rounded commitment to a 48-byte challenge seed, and fresh uniform mask offsets on each attempt. Fix the small secrets and a total challenge expansion function for each matrix before drawing $H$. The same initial state and strategy are used in both games. They can depend on the matrix. The strategy can also know fixed auxiliary data but has no initial dependence on $H$.

A test can interleave coherent reads of $H$, measurements and classical signing attempts on any of the 33 profiles. It may change its next request after a rejection, inspect a successful signature, retry, stop early or make further queries. Every path has at most $T$ attempts. Let $N$ be one plus the cap on **reads and attempts combined**. A projective measurement consumes neither counter. Count every oracle read used in verification and any dummy reads used for mixing.

| Interface | What happens on one attempt |
| --- | --- |
| Real | Draw the mask for this message, read $H$ at the resulting point and run the honest checks. The table stays unchanged. |
| Simulator | Use the full unrounded relation, an independent challenge seed and fresh response offsets. On success update the table at the reconstructed point. A rejection leaves the table unchanged. |

Both return the signature or one generic failure. Both allow observing every such result. The simulator takes the unrounded relation as an input. The ordinary public key alone does not supply it.

For every $s>0$, [QuantumSimulation.lean](../proofs/QuantumSimulation.lean) proves the following bound, with the inequality multiplied through by $s$ in Lean.

$$
|P_{\rm real}-P_{\rm sim}|
   \le T\left(\frac{1}{s} + 8sN^2\,2^{-2301}\right).
$$

[QuantumCertificate.lean](../proofs/QuantumCertificate.lean) instantiates both directions over ordered scalar fields. Setting $T=2^{104}$, $N=1+2^{125}+2^{104}$ and $s=2^{1023}$ gives $8s^2N^2\le2^{2301}$ and hence

$$
|P_{\rm real}-P_{\rm sim}|\le 2T/s = 2^{-918}.
$$

This bounds the change in the probability of a test accepting. Both experiments could accept often. A security conclusion also needs an upper bound on success in the simulated game.

## Why earlier measurements matter

After a classical result has been observed, the table generally no longer looks uniform conditional on that result. Replacing that conditional distribution by a fresh uniform table at each request would discard real correlations. The proof carries a separate **subnormalized** state $u_H$ for every original table. Its squared norm is the probability of reaching this history on that table. For an unreachable history the state is zero. No division by the probability of a branch or a rejection occurs.

For example, the [small exact test](../tests/quantum_budget.py) measures interference between two oracle answers to choose one of two pairs of locations, then retries on a zero. Guessing that the pair is independent of both bits gives success $5/8$. Enumerating the correlated choices gives $257/400$. The example uses a toy signing rule to expose the conditioning issue. These probabilities have no application to LatticePost parameters.

## How Lean composes the steps

### 1. Pay for the same changed address throughout a history

Fix a table $H$ and fresh seed $z$. For each address $x$, let $G_x=H[x\gets z]$ and compare $u=u_H$ with $v_x=u_{G_x}$. Later on, the pairs of tables need only agree off $x$. Define

$$
E=\|u\|^2,\qquad D=\sum_x\|u-v_x\|^2,\qquad
B_c=\frac{N}{c}D+4N(N-c)E .
$$

The clock $c$ starts at one and increases after each read or attempt. At $1\le c\le N$, $D\le B_c$. Measuring a coordinate partition splits $E,D,B_c$ additively over the outcomes.

A coherent read applies a common energy-preserving gate, then an address-preserving involution selected by the answer at each address. Only the $x$ block can differ. A classical signing read at a fixed point routes each state to the branch indexed by the returned seed, leaving zero on the other branches. Only one alternative table can change that answer. In either case the total distance after the read satisfies

$$
cD' \le (c+1)D + 4c(c+1)E.
$$

This follows by completing a square and summing over disjoint address projections. It implies $\sum B_{c+1}'\le B_c$ over the next branches. [QuantumPotential.lean](../proofs/QuantumPotential.lean) proves the accounting and [QuantumLayers.lean](../proofs/QuantumLayers.lean) proves the two read rules.

### 2. Control the continuation after a rejection

Write $F(H,u)$ for acceptance in a remaining strategy using the fresh-seed interface with honest checks. For the same table, the difference between two inputs satisfies

$$
s(F(H,u)-F(H,w))\le E+s^2\|u-w\|^2.
$$

For different tables [QuantumTail.lean](../proofs/QuantumTail.lean) proves

$$
\sum_x [s(F(H,u)-F(G_x,v_x))-E]_+ \le s^2 B_c,
\qquad [a]_+=\max(0,a).
$$

This proof recurses through the actual remaining tree. A future fresh signing attempt uses the same coins and has the same answer on both sides. A successful write may even erase the earlier difference. The two tables still agree off $x$. A failed attempt does not change either one. The continuation can include any remaining measurements and reads allowed by the counters.

### 3. Reindex the fresh signing call

At the current classical node fix a mask draw $d$ with point $x$. In the fresh game swap $H(x)$ and $z$ in the joint uniform sum. This is an involution for each fixed draw. The incoming state in that summand changes from $u_H$ to $u_{G_x}$. Both checks now use the same seed $H(x)$.

- On **success** the write restores $H$ exactly. The common-table inequality applies to the two input states.
- On **rejection** the compared tables are $H$ and $G_x$. The remaining strategy sees the same generic rejection for all these draws. The positive-part estimate applies to that single continuation.

For a fixed matrix let $p_A$ be the worst point probability over profiles, endpoints, digests and targets. Each nonnegative excess is averaged with weight at most $p_A$. The two cases together cost at most $E+2s^2p_A B_c$ in the scaled score. [QuantumSwitch.lean](../proofs/QuantumSwitch.lean) and [QuantumHistory.lean](../proofs/QuantumHistory.lean) verify the swap and the averaging.

### 4. Induct over the game

[QuantumAdaptive.lean](../proofs/QuantumAdaptive.lean) compares three executions at a signing node. First consider the real execution. Next keep the current signing read real and change the remaining calls to fresh ones. Finally switch the current call too. The recursive comparison is charged at most $t-1$ times the incoming bound when $t$ attempts remain. The switch costs one more copy. Measurements sum the charges with their original branch masses. This proves the full comparison without assuming a sequence of intermediate score inequalities.

At the root $D=0$ and $E\le1$, so $B_1\le4N^2$. The bijective mask shift in [QuantumPlay.lean](../proofs/QuantumPlay.lean) equates the fresh game to the actual simulator, including its oracle writes. The [joint matrix bound](../proofs/WideProfiles.lean) gives $\mathbb E_A p_A\le2^{-2301}$. Exchanging the two outcomes of every terminal test proves the opposite direction.

## Scope and checks

[QuantumChecks.lean](../proofs/QuantumChecks.lean) instantiates a four-coordinate Walsh transform, a controlled XOR and a measurement-dependent request. It proves that a changed answer can send the state to the other arm with certainty. One branch stops on success and the rejection branch makes another read and a second request. The exact worst-case cost is three reads and two attempts. The file proves the test fits those bounds and cannot fit a smaller combined budget or fewer attempts.

The model uses finite coordinates over an ordered field and energy-preserving gates with specified adjoints. Interpreting real and imaginary coordinates as pairs gives the usual paper interpretation. The proof does not implement a compiler for arbitrary quantum machines or a physical cost model. A tree can only access the sampled challenge table through its modeled reads and signing calls. Other independent functions can be fixed before the experiment. Their implementation and costs still matter to a reduction.

The [ideal seeded comparison](seeded-proof.md) supplies the setup coupling separately. Open questions include concrete hash and random-generator behavior, finite-buffer fault events that observe a private seed, timing leakage and the computational assumptions in the comparison with ordinary forgery. The smaller $2^{-981}$ allocation in the earlier paper argument uses a different reprogramming bound. The result verified here stands independently of that estimate.
