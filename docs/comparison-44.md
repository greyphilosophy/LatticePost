# A conditional comparison for the ML-DSA-44 interval signer

The question here is whether a new, valid recovery packet can be charged to
outcomes in other experiments. The answer is yes in a **single-key,
expanded-matrix model**. The theorem leaves five probabilities or advantages
to be bounded. It establishes no numerical work factor.

## What counts as a win?

The signer accepts a profile and a payload. A classical attempt returns a
signature or a generic rejection. The finite version can also terminate
the game on a fatal error. A signature already returned under the same
tag cannot win again. A different valid signature on an earlier frame can
win. A new packet must decode under the submitted tag and verify on the
resulting frame. This is the strong event, including repeated messages.

[Verdict44](../proofs/Verdict44.lean) proves this condition directly on raw
packets in `wireEvent`. Internally the search submits a tagged, decoded
entry. Malformed packets have no winning parse. The parser checks the
response norm, hint weight and canonical encoding, including padding.
[Byte44](../proofs/Byte44.lean) and `ordinaryEvent` relate the ordinary
verdict to the explicitly supplied frame and packed signature. Neither
ordinary verdict asks the recovery decoder for help.

## The experiment

- Sample all 4,096 expanded matrix entries independently and uniformly
  modulo $8380417$. Sample the 2,048 short coefficients independently and
  uniformly from $\{-2,-1,0,1,2\}$. Set $t=As_1+s_2$ and publish $A$
  and $p=\operatorname{compress}(t)$. The matrix is already in transform
  order. This is a different setup experiment from generating a seed.
- Give the search only these public inputs. Its state and finite strategy
  may depend on them. For each public input fix a frame digest function
  and a total challenge expansion independently of the challenge table.
  Each expansion gives 39 signed terms. The comparison does not require
  injectivity of either function.
- Draw an independent uniform challenge table indexed by the 64-byte
  digest and the 1,024 high digits. One value is 32 bytes. Six-bit
  packing of the high digits is injective by `inputInjective`. Coherent
  reads in the given finite real-amplitude model, measurements, adaptive
  classical attempts and stopping are allowed. The model makes no
  separate query charge for the fixed digest and expansion functions.
- Every path has at most $2^{128}$ attempts and $2^{128}$ reads, **including**
  the final verification read. [Game44](../proofs/Game44.lean) compiles
  that read into the test. These are query ceilings. They give no
  lower bound on the cost of a forgery.

## The inequality

[Comparison44](../proofs/Comparison44.lean) proves `strongComparison`.
[Finite44](../proofs/Finite44.lean) proves `finiteComparison` with the same
right-hand side. In the file's notation, for each admissible plan,

$$
P_{\rm win} \le O + D_1 + D_2 + C + S + 2^{-880}.
$$

| Term | Exact meaning in this comparison |
| --- | --- |
| $O$ | `ordinaryRisk`. A specified client receives $A,p$, makes no signing calls, and presents an ordinary frame and signature against the original read-only challenge table. The client uses a random lift of $p$ internally. |
| $D_1$ | `advantage (original plan)`. Absolute difference between the structured and uniform column experiments for the specified test that receives $A,t$ and scores ordinary acceptance. |
| $D_2$ | `advantage (rounded (original plan))`. The same difference for the test that rounds the input column, draws a compatible lift, and then runs the first test. |
| $C$ | `collisionRisk`. In the structured experiment, the submitted and latest matching logged frames are different and have the same digest. |
| $S$ | `matrixRisk`. In the structured experiment, the logged response difference supplies a nonzero short systematic relation for $A$. |
| $2^{-880}$ | The additive error in replacing the signing interface for the stated budgets. |

The entries are scores for specified clients. Substituting general
security assumptions requires showing that each client belongs to the
class covered by that assumption, with its resource overhead. There is
no generic small upper bound here on the digest term for an arbitrary
fixed function. Even a constant digest is allowed in the inequality.

## Why the public comparison works

1. [Quantum44](../proofs/Quantum44.lean) bounds the change in the final
   score when replacing honest attempts by simulated proposals. The
   simulator uses the full $t$. It can replace an answer on release.
2. [Client44](../proofs/Client44.lean) realizes that view by a private
   newest-first log. Coherent reads consult the log before using the
   original value. A rejection adds nothing. `viewedCons` handles two
   releases at the same address. The base table is read-only.
3. For a fresh winning entry, `splitWin` uses the most recent matching
   release. Without a match the ordinary verifier accepts on the base
   table. At a match, different frames give the digest event. For the
   same frame, freshness and canonical encoding imply distinct signatures.
   [Binding44](../proofs/Binding44.lean) proves that the difference $z$
   is nonzero, $\lVert z\rVert_\infty\le261986$, and
   $\lVert\operatorname{center}(Az)\rVert_\infty\le380930$.
   `systematic` checks the completed relation. This part establishes
   the implication only.
4. Round the column and sample an independent lift **in the uniform
   experiment**. The first, interior and last rounding cells have sizes
   4,097, 8,192 and 4,096, respectively. Using 33,562,624 equiprobable
   choices per coefficient permits exact sampling in each cell.
   `twice` checks an involution on the column and these choices.
   `uniformEq` proves equality of scores by reindexing the finite average.
   Returning to the structured experiment costs $D_1+D_2$. The proof
   never gives the actual low digits to the ordinary public client.

## Finite buffers and resources

For `finiteComparison` use 1,069 fresh uniform 32-bit words per attempt.
A partial expansion must agree with the total public function wherever it
succeeds. If either buffer is short, the game ends with score zero. The
proof couples one such step to a full draw and uses nonnegative future
scores. It adds no tail penalty to this **upper** bound. Exposing a failure
and continuing, or conditioning on completion, changes the game. The
separate [completion analysis](completion.md) concerns availability.

[Cost44](../proofs/Cost44.lean) checks every path of the simulated client.
The accounting allows one private draw per attempt, at most $2^{128}$
log slots and at most $2^{257}$ serial record inspections including two
scans on submission. A packed record needs at most 4,443 bytes, consisting
of the frame (at most 1,191), signature (2,420) and cached address (832).
The corresponding fields use less than $2^{144}$ bits over all slots.
This excludes the search state, metadata, workspace, and any physical
cost of coherent access. A draw here includes a full independent bundle
of offsets and a fresh seed. There is no gate-count or running-time claim.

## Finite public clients and byte queries

[WordComparison44](../proofs/WordComparison44.lean) also prices the
auxiliary randomness. In `wordComparison` the same five kinds of terms
are evaluated with finite clients. Write $T$ for `wordTest plan plain`.
They are `ordinaryWords plan`, `advantage T`, `advantage (reround T)`,
`structured (wordTest plan digestEvent)` and
`structured (wordTest plan matrixEvent)`. Each test requires a consistent
decoded submission. The ordinary verifier gets its frame explicitly.

[Draw44](../proofs/Draw44.lean) supplies 1,069 independent 32-bit mask
words for the selected profile and a 32-byte seed per simulated attempt.
[LiftWords44](../proofs/LiftWords44.lean) uses up to 1,280 independent
32-bit words once to obtain 1,024 uniform choices among 33,562,624
values for the public lift. The bound on these private bits per client is

$$
1280\cdot32+t(1069\cdot32+32\cdot8)<2^{144},\qquad t\le 2^{128}.
$$

This figure excludes key generation, the oracle and the search's own
state and measurements. The finite version replaces the additive term by

$$
3\cdot 2^{-288}+2\cdot 2^{-880}\le 2^{-286}.
$$

The three mask allowances each cover at most $2^{128}$ attempts at
$2^{-416}$ per attempt. The other two charges cover a short lift and
the signing simulation. The bound measures approximation error. All
five client terms remain in the inequality.

[ByteComparison44](../proofs/ByteComparison44.lean) proves `byteComparison`
for the same finite clients starting from raw packets, `Packed.trial` and
`Packed.serialize`. The model allows coherent reads with arbitrary input
bytes, strength selector and requested prefix length.
[Domain44](../proofs/Domain44.lean) and [ByteReader44](../proofs/ByteReader44.lean)
route exactly the SHAKE256 inputs consisting of a 64-byte digest followed
by 768 bytes packing 1,024 six-bit digits below 44. Only the first 32
output bytes at those inputs come from the independent table. Longer
reads share the same prefix. Tails, malformed inputs and other domains
retain their fixed source, which can depend on the public inputs and
must be independent of that table. All supported frame lengths were
checked for separation from this domain. The proof also covers raw
submissions that fail to parse. They score zero.

Run `python3 tests/comparison44.py` for separate checks of the rounding
cells, finite lift tail, resource arithmetic, raw prefixes and log order.

## Remaining scope

The result does not replace the expanded setup by actual seeded key
generation. It does not analyze arbitrary coherent calls to a single
concrete SHAKE implementation, or a service with multiple users and
persistent failure state. [The implementation notes](implementation-44.md)
identify the arithmetic that has been matched to the signing model.
No numerical estimate of any of $O,D_1,D_2,C,S$ is supplied here.
