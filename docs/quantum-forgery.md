# Quantum forgery comparison in the expanded-key model

**Lean now connects a LatticePost forgery at a new verification point to ordinary ML-DSA-65 verification for all 33 profiles.** The comparison is one-way. The constructed ordinary reader gets only the public key and makes zero signing requests. The cost of simulating the original strategy and the two additional security terms still matter.

For one key, let $Q\le 2^{125}$ count outside challenge reads including the final verification and let $T\le 2^{104}$ count signing attempts, including rejections. Both caps apply on every branch. The result in [QuantumComparison.lean](../proofs/QuantumComparison.lean) is

$$
\boxed{P_{\rm LP}\le P_{\rm ord} + 2D + C + 2^{-918}.}
$$

| Term | Experiment in Lean |
| --- | --- |
| $P_{\rm LP}$ | `lp` counts wins at a new pair of frame and reconstructed commitment under the real mathematical signing rules. |
| $P_{\rm ord}$ | `structured (rounded g)` scores the constructed reader on the ordinary verifier with the original challenge table. |
| $D$ | `advantage (pairedTest g)` is the absolute difference in acceptance of **one** decision test on a structured or uniform column. |
| $C$ | `uniform (pairScore g)` counts wins in the uniform simulation where two distinct frames share a digest. |
| $2^{-918}$ | [The signing replacement](quantum-simulation.md) bounds the change in success when the simulator answers all signing attempts. |

The theorem derives these relations from the games and the caps. It puts no numerical upper bound on the first three terms on the right. In particular $2^{-918}$ measures the change in one experiment. It says nothing by itself about how often the original or simulated game can be won.

## Inputs and observations

Sample a uniform expanded matrix $A$ and an independent uniform challenge table $H$. In the structured experiment choose 2,816 independent small coefficients from nine values and form $t=As_1+s_2$. The uniform experiment replaces $t$ with 1,536 independent uniform field elements. Write $p$ for the rounded public digits. The strategy, initial state and digest function see the key through $(A,p)$ only. The challenge expansion function is fixed independently of $H$.

The finite strategy interleaves coherent challenge reads, projective measurements and classical signing attempts. It can switch profiles, continue after a rejection or stop early. A submission gives a profile, a symbol word and a mathematical signature. Only a successful reply adds its frame and reconstructed commitment to the history. A win must match the response box and have a new pair. A different signature at a repeated pair is handled in the [strong comparison](strong-comparison.md). [WideChecks.lean](../proofs/WideChecks.lean) proves uniqueness of the word within a profile. The ordinary verifier checks the response bound, hint weight and the full 48-byte seed at the public verification point. It imposes no box or history requirement.

## How the proofs connect

1. **Count verification.** [QuantumFlag.lean](../proofs/QuantumFlag.lean) extends the basis by one blank bit. The search leaves that bit blank. One read flips it exactly on acceptance. [QuantumForgeryGame.lean](../proofs/QuantumForgeryGame.lean) proves that compiling the game this way preserves its score and respects both budgets. [QuantumReal.lean](../proofs/QuantumReal.lean) applies the signing theorem at each fixed secret sample and averages over secrets. This gives $P_{\rm LP}\le S+2^{-918}$ where $S$ is the structured full-column simulation score.
2. **Make the simulator read-only.** [QuantumReader.lean](../proofs/QuantumReader.lean) defines a client with local randomness, measurements, reads and classical output. Its type has no signing operation. Only a successful trial adds a private override. At each basis address the newest matching override controls the response, falling back to the original answer. The resulting gate equals a read of the modified table on every state. There is no measurement of the queried address.
3. **Check the full challenge input.** [QuantumPartition.lean](../proofs/QuantumPartition.lean) proves an exact split at every submission and lifts it through the tree. If the digest and commitment together miss every successful write, the reader passes the same signature to the ordinary verifier. A winning new point at a matching address supplies two distinct frames with the same digest. [QuantumCollision.lean](../proofs/QuantumCollision.lean) also bounds $C$ by the success of a client that returns just that pair. Its judge checks distinctness and digest equality without seeing $H$.
4. **Supply only a public key.** The full simulation uses $t$. The ordinary reader instead draws one compatible synthetic column from $p$ and keeps it for the entire run. [QuantumLift.lean](../proofs/QuantumLift.lean) uses the [within-cell rank swap](ordinary-comparison.md#why-the-synthetic-column-works) to prove equality in distribution for **uniform** columns, including the unequal end cells. If $U$ is full-column success on uniform inputs and $V$ is the rounded reader's success there, $U=V+C$. No such equality of lifts is assumed for structured keys.
5. **Pay for changing the key distribution.** On input $(A,t)$ flip a fair coin. One branch runs the full-column test. The other samples the lift and accepts precisely on ordinary failure, including aborts and filtered submissions. The acceptance probabilities are $(1+S-P_{\rm ord})/2$ and $(1+U-V)/2=(1+C)/2$. Their absolute difference $D$ gives the displayed bound. The coin accounts for the factor two. The test runs one branch once and never replays a quantum state.

## Two useful special cases

[QuantumSpecial.lean](../proofs/QuantumSpecial.lean) proves `direct` for **zero signing attempts**. For any fixed key, table and starting state, the reader has exactly the same success as the LatticePost strategy. The equality holds for any synthetic column. No decision or collision term is needed, even if the digest function has collisions. This equality concerns the reader constructed from that strategy. An arbitrary ordinary signature need not decode to its signed frame.

The same file proves `averaged` for a nonempty finite list of independent auxiliary settings. Sample a setting before the key and table. Average each world's score **before** taking the absolute difference. This charges the advantage of one randomized decision test. The theorem does not enforce black-box access or query limits for those auxiliary functions. A concrete instantiation must justify that access separately.

## Checks and limits

[QuantumForgeryChecks.lean](../proofs/QuantumForgeryChecks.lean) verifies a measured choice of frame, a possible retry, interference after a successful write and a final submission. The exact limits are five reads and two attempts. A second write at one address takes priority even during a coherent read. [The Python checks](../tests/quantum_forgery.py) enumerate a separate four-address toy game with rational amplitudes, uneven rounding cells and all 256 tables. They compare a mutated table to read-only routing, check that rejection leaves the history unchanged, test a collision after a successful write and distinguish the structured and resampled laws.

The read budget uses answer-controlled gates. A conventional reversible implementation may pay two base calls per such read to compute and uncompute the answer, plus the cost of coherent lookup. Charge the reader for lift coins, up to $T$ local attempts, issued points, overrides and verification. The finite sums in Lean define probabilities. They are not runtime loops for the reader.

The endpoint is an ideal **expanded-key** ordinary verifier. The [ideal seeded theorem](seeded-proof.md) now derives the key from separate ideal tables and charges for hidden setup reads. The [wire theorem](wire-proof.md) covers mixed reads of ideal streams, canonical encodings and fatal stops on finite-buffer failures. The [broader comparison](quantum-comparison.md) also discusses a digest estimate. The estimate, concrete SHAKE, mask generation, instruction-level timing, general circuit compilation and actual running costs still need independent justification. Neither the reduction nor its tests establish a 128-bit work factor, a reverse reduction, protection against every form of leakage or [production readiness](production.md).
