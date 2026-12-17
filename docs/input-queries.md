# How much of the public column must a solver read?

The following are **lower bounds on input access** for the two [direct reduction games](quantum-hardness.md). At advantage or success at least $7/32$, even a solver with unlimited local computation must make at least **43 quantum reads** in the decision game or **1,104 quantum reads** in the target game, respectively. Each read returns one coefficient. A complete column is 1,536 coefficients. These results leave open the work after loading it.

| Game and score to reach | Classical reads required | Quantum reads required |
| --- | ---: | ---: |
| Full Module-LWE, advantage $\ge 7/32$ | 86 | 43 |
| Full Module-LWE, advantage $\ge 2^{-130}$ | 11 | 6 |
| Seed target, success $\ge 7/32$ | 1,161 | 1,104 |
| Seed target, success $\ge 2^{-129}$ | 1,156 | 1,098 |

The [fixed circuit corollary](#gate-counts-with-separate-outputs) also gives gate bounds for a separate output register. These are necessary counts in the specified models. None is a sufficient count. In particular, the two lower bounds apply to different tasks and cannot be added.

## Input convention

Supply the expanded matrix $A$ for free. The only channel for the unknown column $x$ is a read of one of its **coefficient-domain** residues in $\mathbb F_q$, where $q=8380417$. This allows coherent addresses and a reversible response, such as XOR of the 23-bit encoding into a register. Count all preprocessing of $x$, including rounding or forming a public key. No advice correlated with $x$ is available. All information independent of the column conditional on $A$ is free, provided it has the same conditional law in the two decision experiments. This includes access to fixed independent hash tables and expansion tapes. Fix those tables and the independent coins first.

The decision computation ends with the output bit, including any internal verification. The target computation must **output the entire offer** before the independent judge checks it. If a wrapper computes part of the offer using the column, charge those reads to the wrapper. Giving a signature to a judge that derives the vector for free would change the task. No column-dependent oracle, rounded key, seed encoding the column, or transformed copy is included for free. Reads here are different from the raw hash calls $r$ in the [reduction budget](resource-bounds.md).

With $s$ reads, every final amplitude is a sum of functions each depending on at most $s$ coordinates. Indeed, each query is a sum over addresses and residue values of a fixed matrix times one indicator $[x_i=v]$. Intervening operations preserve this form. Defer measurements to registers, keep randomness in an environment and use controlled dummy steps on stopped paths. The acceptance probability has degree at most $2s$ in this sense. A classical decision tree has degree at most $s$ by summing its leaf indicators. This is the finite-alphabet form of the [polynomial method of Beals et al., Lemmas 4.1–4.2](https://arxiv.org/pdf/quant-ph/9802049#page=4).

In the additive Fourier basis $\chi_y(x)=\exp(2\pi i\langle y,x\rangle/q)$, dependence on a set of coordinates restricts the support of $y$ to that set. Use uniform measure for all Fourier norms.

## Full Module-LWE

Here $x=t$ is either uniform or $As_1+s_2$. All 7,680 entries of the expanded matrix in transform order are independent uniform residues. The five input and six error polynomials have independent coefficients uniform in $[-4,4]$. The [matrix definition](../proofs/MatrixRank.lean) and [witness map](../proofs/Witness.lean) fix the domains. The ring parameters agree with [FIPS 204, Table 1 and §7.5](https://doi.org/10.6028/NIST.FIPS.204). The uniform expanded-matrix hypothesis is essential.

**Step 1.** Write $p_A(t)\in[0,1]$ for the acceptance probability and $h_A(y)=\mathbb E_{s_1,s_2}\chi_y(As_1+s_2)$. If $p_A$ has degree at most $k$, the constant term cancels against the uniform experiment. By Cauchy–Schwarz over $A,y$ and Parseval, $\mathbb E_A\sum_y|\widehat p_A(y)|^2\le1$, so

$$
D^2\le \sum_{1\le |y|_0\le k}\mathbb E_A |h_A(y)|^2.
$$

This permits the decision rule to depend arbitrarily on $A$.

**Step 2.** Let $F$ be the 256-point negacyclic evaluation matrix over $\mathbb F_q$. Transform each of the six rows of the dual vector by $F^{-T}$ so that it pairs with the transform-domain output. Let $J$ contain the frequencies where at least one transformed row is nonzero and put $R=|J|$.

Expand the squared magnitude using two independent short pairs. Averaging each matrix entry annihilates a nontrivial character. For a term to survive, all five input polynomials of the two copies must agree at every frequency in $J$. This follows because at each active frequency some output multiplier is nonzero and all five matrix entries of that row are uniform and independent. The error phase has magnitude one. Given the second copy and all but the first $R$ coefficients of each first-copy polynomial, the remaining coefficients are forced by a Vandermonde system at $R$ distinct roots. Each forced coefficient has probability at most $1/9$, hence

$$
\mathbb E_A |h_A(y)|^2\le 9^{-5R}.
$$

**Step 3.** For a *fixed* $J$, each original row of $y$ is a sum of $R$ exponential sequences with bases among the odd powers of 1753. Any $R$ consecutive coefficients determine that row by the same Vandermonde argument. A window wrapping past index 255 uses a known minus sign since each base raised to 256 is $-1$.

Consider one common cyclic window of length $R$ in all six rows. A uniform starting offset sees at most $kR/256$ nonzeros on average. Set $m=\lfloor kR/256\rfloor$. At least a fraction

$$
\delta = \frac{256(m+1)-kR}{256(m+1)}
$$

of the windows have at most $m$ nonzeros by Markov's inequality. If $m=0$, a zero window forces the entire vector to vanish. Otherwise a window can be encoded by $m$ ordered position/value tokens padded with a sentinel. There are $1+6R(q-1)\le6Rq$ choices per token. Count pairs of a vector and a good starting offset. Each vector gives at least $256\delta$ pairs, while each offset permits at most $(6Rq)^m$ vectors. Thus the number for this $J$ is at most

$$
B(k,R)=
\begin{cases}
0 & m=0,\\
\lceil1/\delta\rceil (6Rq)^m & m>0.
\end{cases}
$$

Summing over frequency sets gives $D^2\le M(k)=\sum_{R=1}^{256}\binom{256}{R}B(k,R)9^{-5R}$. Exact arithmetic gives $M(85)<(7/32)^2$ and $M(10)<2^{-260}$. This rules out 42 and 5 quantum reads respectively, even if the matrix and its complete preprocessing are free.

## Seed-based SelfTargetMSIS

Fix $A$ and a particular output $o$, including the input, original seed, challenge $c$, marks and vectors. The uniform column is $x=b$. Subtract the two [judge equations](../proofs/QuantumTarget.lean) for columns accepting this same output. In each row their difference $d$ satisfies $cd=0$ modulo $q$ in the negacyclic ring.

Partition each coefficient into bins by dividing its representative in $[0,q)$ by 171,029 and taking the integer part. There are 49 bins. If the two columns fall in the same bins, each difference has magnitude at most 171,028. The challenge contains 49 signed shifts, so each product coefficient has magnitude at most $49\cdot171028=8380372<q$. The product must therefore vanish over the integers.

An odd sum of signed shifts is injective over the integer ring. Modulo two, $X^{256}+1=(X+1)^{256}$ and $c(1)=1$, so $c$ is a unit there. Thus $d$ is even, and repeated division by two forces $d=0$. [OddChallenge](../proofs/OddChallenge.lean) proves the parity step by halving the shift period. This permits repeated shifts and requires no inverse modulo $q$.

Consequently a single offer succeeds on at most $49^{1536}$ columns. [ColumnBound.count](../proofs/ColumnBound.lean) proves the counting bound for any deterministic encoder with $d$ messages. Its success is at most $d(49/q)^{1536}$. In particular a fixed-length classical summary requires at least 26,700 bits to reach $7/32$. A classical $s$-read transcript has at most $q^s$ answers after padding, since the addresses are determined by the preceding answers and fixed coins.

For quantum reads, the final pure states over all columns lie in a common subspace of dimension at most

$$
L(s)=\sum_{j=0}^s \binom{1536}{j}(q-1)^j.
$$

Indeed the amplitude argument gives a vector expansion with one fixed vector per allowed Fourier character. Let $\Pi$ be the projector onto their span, $\rho_b$ the final state and $E_o$ the measurement effect for output $o$. As $\rho_b\preceq\Pi$, sum $\operatorname{tr}(E_o\rho_b)\le\operatorname{tr}(E_o\Pi)$ over accepting columns and then over outputs. Since $\sum_o E_o\preceq I$ for the offers, success is at most $L(s)(49/q)^{1536}$. No independence between the measured answer and $b$ is assumed.

For $z=3/2^{23}$, $z^s L(s)\le(1+(q-1)z)^{1536}<4^{1536}$. The resulting bounds at $s=1103$ and $1097$ are strictly below $7/32$ and $2^{-129}$, respectively.

## Gate counts with separate outputs

There is also a lower bound in a fixed circuit model. Encode the column by its 23-bit residues in coefficient order. The designated output wires start independent of the column. The circuit may use arbitrary column-independent ancillary state, advice about $A$ and a fixed sequence of gates acting on at most two bits or qubits each. Count any operations that depend on the input, including copying, coherent address selection and intermediate control. Use a final readout restricted to the designated output wires. For the quantum claim use a unitary circuit with a final measurement and no postselection. A single output qubit suffices for a decision bit.

Trace the output wires backwards. A gate on two wires already in the set adds nothing. One touching just one live wire adds at most one other wire. Disjoint gates have no effect. For a quantum circuit the same rule follows by conjugating the output measurement effect, tensored with identity elsewhere, by each gate in reverse order. Thus the entire output distribution depends on at most $g$ initial column bits after $g$ two-wire gates. This holds even with many output wires because all start separate from the input.

**Decision.** Those $g$ bits reside in at most $g$ coefficients. The acceptance function therefore has Fourier degree at most $g$, even in the quantum circuit. The two decision inequalities above require at least **86 gates** to reach $7/32$ and **11 gates** to reach $2^{-130}$. A single output wire depends on at most $2^d$ wires after $d$ layers of disjoint two-wire gates. The resulting depth lower bounds are 7 and 4 respectively.

**Seed target.** Group inputs by the at most $g$ bits influencing the output. Each group has one common output distribution. For any fixed offer, at most $49^{1536}$ columns in the group can accept it. Average over the group's output distribution and sum over groups. Success is at most $2^g(49/q)^{1536}$. Reaching $7/32$ therefore requires **26,700 gates** and reaching $2^{-129}$ requires **26,573 gates**. [GateCone.gateMinimum](../proofs/GateCone.lean) proves the first implication end to end for deterministic two-wire gates, with arbitrary decoding on the designated wires. Its proof constructs a list of at most one extra initial bit per gate. The exact count applies for each fixed matrix, expansion and original oracle. Independent classical randomness preserves the inequality by averaging.

These counts are sensitive to the circuit interface. If $f$ designated wires are also initial column wires, replace $g$ in the dependence bound by $f+g$. For gates of varying widths $a_i\ge1$, the corresponding bound is $f+\sum_i(a_i-1)$. In particular, a large oracle or memory lookup cannot silently count as a two-wire gate. This is a lower bound on data dependence. It does not constrain the subsequent arithmetic once the input has been copied.

## Verification boundary

[InputQueries](../proofs/InputQueries.lean) checks the numerical inequalities in the Lean kernel. Its recurrence carries $\binom{256}{R}9^{1280-5R}$, with an exact division at every step. [The independent tests](../tests/resource_bounds.py) recompute the full sums using rational arithmetic, exercise a small ring with a nontrivial modular kernel and check character cancellation on small matrices. The quantum query and gate arguments, Fourier estimate, Vandermonde window count and projector argument above are **paper proofs**. Lean establishes the integer challenge lemma, column counting theorem, deterministic target gate bound and arithmetic. It does not yet connect a quantum query machine to those analytical bounds.
