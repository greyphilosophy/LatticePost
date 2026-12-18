# From finite mask words to ordinary verification

[Machine44.honest](../proofs/Machine44.lean) checks a successful ML-DSA-44
arithmetic attempt, recovery of the original frame and acceptance by a
separate ordinary verifier. It applies to **every profile, payload and
mask tape**, given the key and hash interfaces below. `trialEq` is
stronger at the attempt boundary. It also covers ordinary rejection and
fatal exhaustion. [Packed.honest](../proofs/PackedLoops.lean) extends
the successful-attempt statement to the radix and field loop models.

[Checked.call](../proofs/Call44.lean) adds the finite arrays and the
[sequential budget model](signer-accounting.md). It finds the releasing
attempt within the smaller of the call and lifetime limits. It then
proves the byte length, exact recovery and ordinary verification.
[ScanArray](../proofs/ScanArray.lean) checks the masked OR writes
of the word sampler. [BallArray](../proofs/BallArray.lean) checks the
sign word and both coefficient scans for each candidate, including
the final partial state when there are too few accepted candidates.
These are functional array models. The source and compiled code still
require separate correspondence checks.

## Inputs and outputs

Supply an expanded matrix $A$, short secrets $s_1,s_2$ and $\rho$.
The model computes $t=As_1+s_2$ and uses a public key containing $\rho$
and the rounded column. The verifier is given the same expanded $A$.
Supply one fixed source of hash output streams, a tag-selected exact-size
payload, and 1,069 mask words. The verifier's total challenge expansion
must extend successful expansions from the first 256 bytes of the
corresponding stream. The theorem does not require a random oracle or
random masks.

For every successful result $s$, packing gives 2,420 bytes. Conversion
of the tagged packet returns the exact framed message and the **unchanged**
signature. The ordinary verifier receives that frame separately, reads the
public column, parses the signature, reconstructs the commitment using
hints and checks the challenge seed. It does not decode payload digits
from the response. The frame includes the versioned label, NUL and tag.

## Where the code and model meet

| Reference operation | Machine-checked statement |
| --- | --- |
| `residue` and the cutoff in `sample` | [WordArithmetic](../proofs/WordArithmetic.lean) proves the floor reciprocal estimate, one correction, widened product bounds and equality of the selected residue to the abstract sampler in both modes. |
| Masked writes in `sample` | [MaskScan](../proofs/MaskScan.lean) projects the inner loop onto one output location. With enough words it returns precisely the first required accepted residues in order. The skip limit and success predicate coincide. |
| `subtract_q`, `reduce` and unsigned checks | [FinishArithmetic](../proofs/FinishArithmetic.lean) proves the borrow mask and two subtractions implement reduction in the stated range. The unsigned interval, response norm, strict low and adjustment checks and high-digit change agree with the mathematical tests. |
| `roots`, `ntt` and `inverse` | [Butterfly](../proofs/Butterfly.lean) checks both table cursors and the signed twiddle factors. [ForwardNTT](../proofs/ForwardNTT.lean) proves equality to polynomial evaluation for any 256 inputs. [InverseNTT](../proofs/InverseNTT.lean) proves cancellation, final scaling and equality with the abstract inverse. |
| `challenge` and `product` | [SparseChallenge](../proofs/SparseChallenge.lean) proves distinct positions and agreement with the ordered pair of coefficient writes, including equal indices. [ChallengeProduct](../proofs/ChallengeProduct.lean) connects the transform of that vector to the signed polynomial action in both modes. |
| `finish_trial` | [FinishModel](../proofs/FinishModel.lean) proves the residual checks and hint bits in both modes. It connects all 44-mode acceptance predicates to `Sign44.check`. The model summarizes the failure flag by a conjunction and the hint budget by the final count. |
| `attempt` | [Machine44](../proofs/Machine44.lean) composes the integer mask scan, matrix products, challenge writes, centered products, checks and hints. `trialEq` identifies all three outcomes with [Bounded44](../proofs/Bounded44.lean), using the same finite tapes. |
| Radix conversion | [RadixLoops](../proofs/RadixLoops.lean) and [RadixIndex](../proofs/RadixIndex.lean) relate byte division, bin recovery and the final carry rejection to the codecs in both modes. |
| Field access | [ReadField](../proofs/ReadField.lean) checks conditional loads and field extraction. [PutField](../proofs/PutField.lean) proves that masked OR writes agree with packing, including fields sharing a byte. |
| Packed attempt | [PackedLoops](../proofs/PackedLoops.lean) connects the mask base, challenge address and signature serialization to the mathematical model. `recoverEq` holds on every input packet, including malformed packets. |
| Output and verification | [Wire44](../proofs/Wire44.lean), [Verify44](../proofs/Verify44.lean) and [Byte44](../proofs/Byte44.lean) prove canonical packet, high-digit, public-key and byte-verification properties. |

## What still requires a separate argument

The arithmetic theorem above starts at decoded mask words and an
expanded key. The [input and initialization proofs](expanded-keys.md)
also cover byte decoding, expanded-key consistency and bounded matrix
expansion from the public seed. [Selected expressions and loops](source-correspondence.md)
are checked against both C configurations. [VerifiedPrefix44](../proofs/VerifiedPrefix44.lean) proves the
required agreement for every verifier reading at least 248 index bytes
after the eight sign bytes from the same stream.

Other operations, including disjoint butterfly updates and the packing
and radix loops, use hand-written models. Pointers, all integer
conversions, timing, erasure, compilation and whole-program C behavior
require separate review. The entropy provider, concrete SHAKE and
OpenSSL verification, application padding and the choice of a trusted
public key are outside the theorem.

## Reproduce

Run `sh proofs/check.sh --wire` with the pinned Lean and ML-DSA-capable
OpenSSL, then `sh reference/check.sh`. The former compares all 33 profiles
per mode across Lean, C and Python. The 44-mode suite checks sparse-hint
padding and counters, interval endpoints, public-key packing, six-bit
challenge input, mask boundaries and recovered OpenSSL fixtures.
The latter runs the compiled reference, compares complete traces against
the independent arithmetic in Python, exercises all basis vectors and
all 65,536 monomial products, and checks the signed input range for
reduction. Run `LP_SANITIZE=1 sh reference/check.sh` on a host that
supports the compiler sanitizers.

These executable tests provide separate evidence about the implementation.
They do not extend the scope of the Lean theorems.
