# Intermediate memory in recovery and packing

The new result covers both ML-DSA-44 and ML-DSA-65 builds of the research
reference. Pick any point in the modeled buffer operations, even between
two accesses to a shared byte. Given live inputs, the provider model and a
choice of cleanup contents, **a typed memory state exists at that point
and every state satisfying the operation contracts agrees with Lean**.

This is a source-level result for the paths below. The C front end, the
translation into Lean and the interpretation of the C contracts still
need independent review. The reference source and API are unchanged.

## Start with the theorem statements

| Path | Result | Scope |
| --- | --- | --- |
| Public recovery | [recoveryPrefixes](../proofs/RefineTheorems.lean) | Argument guards, initial clear, capacity lookups, local frame, decoder, verification inputs, conditional output copy and cleanup. Covers success, rejection and provider failure. |
| Recovery during signing | [nestedPrefixes](../proofs/RefineTheorems.lean) and [reuseRefines](../proofs/RefineReuse.lean) | The output and signature occupy different ranges of one workspace. The caller's key and candidate are preserved. |
| Both signing writers | [writerPrefixes](../proofs/RefineTheorems.lean) | Initial clear, all destination loads and stores of `put_field`, preservation of the seed or hash prefix, exact output and masked field readback. Field values are inputs. |
| Signature suffix | [finishPrefixes](../proofs/RefineFinish.lean) | All byte operations on the suffix from the clear through the final mask. The seed is unchanged. The signed vectors, width and decision computations come from the finishing model. |

A prefix can end before the first operation, at a repeated address, on an
early exit or after the last store. This quantification is over all inputs
satisfying the hypotheses. The tests below give separate evidence for the
mapping between that model and the two C translation units.

## What is proved at a step

[RefineTrace](../proofs/RefineTrace.lean) gives a functional replay over
the [WP Typed byte chunk](memory.md). A load records the current value
and requires read permission. A store requires write permission. Every
provider input observation checks the full buffer against memory at the
call. The immutable length table uses a separate element index and the
[extracted scalar definitions](../proofs/ScalarSource.lean).

[RefineRelation](../proofs/RefineRelation.lean) gives the corresponding
logical clauses independently. A store specifies one value and preservation
of every other cell. A copy requires separated ranges and byte equality
with the source in the post-state. A clear specifies zero at each index.
Each operation may produce a fresh typed chunk. The theorem `effectEq`
derives a unique update from those clauses. Then `runsEq` and `prefixEq`
lift the result to arbitrary prefixes. The proofs do not assume equality
of final buffers, previously decoded bytes or a returned-call observation.

For cleanup, the witness supplies arbitrary typed contents **inside** the
cleansed interval. All other cells must be preserved. This permits even
unchanged contents. It gives no physical erasure guarantee. The external
recovery result hides the local stack and holds for every such witness.

## Recovery

[RefineControl](../proofs/RefineControl.lean) interprets the
[generated control tree](../proofs/RecoveryProgram.lean) with memory
events. A null destination returns immediately. Other argument errors
follow the caller-buffer clear. A bad length can trigger a table read
without any decoding. The [source check](../tests/source_refinement.py)
compares the pinned sources, scalar definitions, loop expressions, control
tree and conditional access sites for both builds.

[RefineField](../proofs/RefineField.lean) checks the byte indices and values
of field reads. [RefinePass](../proofs/RefinePass.lean) and
[RefineScan](../proofs/RefineScan.lean) follow the current chunk through
each carry pass. An invalid coefficient stops before the byte updates.
A final carry error stops after them. [RefineDecode](../proofs/RefineDecode.lean)
composes these steps on separated ranges, which may share an allocation.

[RefineFrame](../proofs/RefineFrame.lean) keeps the label including its NUL
and the following tag intact during decoding. [RefineProvider](../proofs/RefineProvider.lean)
derives the bytes observed at verification and the exact source of a
successful copy. [RefineRecovery](../proofs/RefineRecovery.lean) states
the entry conditions, including valid slices, fresh local storage and
the label contents. External calls preserve the buffers according to their
contracts. A provider observation specifies the arguments of one call.
It makes no assertion about the provider's internal read order.

## Signing byte operations

[RefineWriter](../proofs/RefineWriter.lean) derives the field postcondition
from each OR assignment. [RefinePacking](../proofs/RefinePacking.lean)
composes updates even when successive fields share a byte.
[RefineClear](../proofs/RefineClear.lean) supplies the initial zeroes by
the actual suffix loop or the commitment clear contract.

[RefineResponse](../proofs/RefineResponse.lean) shows that the packed
response and untouched hint space coexist in one chunk.
[RefineHints](../proofs/RefineHints.lean) follows each slot load, OR-store
and row endpoint assignment. [RefineMask](../proofs/RefineMask.lean)
checks every final load and store. Together with
[finishEq](../proofs/HintSuffix.lean), this gives canonical suffix bytes
on success and a zero suffix on rejection. The suffix has 2,388 bytes
in mode 44 and 3,261 bytes in mode 65.

The [paired suffix theorem](../proofs/RefinePaired.lean) proves that at
fixed mode and workspace location, changing the vectors and acceptance
outcome preserves the sequence of byte addresses and load/store kinds.
This projection discards values. Recovery can stop early. Its paired
result assumes identical public input buffers and the same provider.
The [broader conditional trace argument](flow.md) explains retry decisions.

## Reproduce and interpret the checks

Run the [source comparisons](../docs/source-correspondence.md) and
`sh proofs/check.sh --wire` with the pinned toolchain. The comparison
drivers use public synthetic fixtures only. They compile instrumented
copies inside temporary directories, check ordinary C results as well,
and compare ordered records directly. Set `LP_SANITIZE=1` to add address
and undefined-behavior sanitizers to these C tests.

| Comparison | Recorded evidence |
| --- | --- |
| [Recovery](../tests/refine_path.py) | 25 cases per mode. Both capacity extremes, all argument and decoding failures in the fixture set, setup errors and verification outcomes. Includes relative addresses, individual values, table indices, block operation lengths and complete provider input bytes. |
| [Packing](../tests/writer_path.py) | 16 destination buffers including occupied bytes. The tests compare 79,872 individual reads and writes, and check the final buffers with a separate bit encoder. |
| [Finishing](../tests/hint_path.py) | 26 cases per mode, including counts 255, 256 and 257, empty rows and over-capacity rejection. The tests compare 9,519,406 individual suffix accesses and check the output independently from the marked positions. |

Lean proves the executable versions agree with the logical operations in
[RefineFast](../proofs/RefineFast.lean), [RefineArray](../proofs/RefineArray.lean)
and [RefineFinishArray](../proofs/RefineFinishArray.lean). A passing
comparison exercises particular inputs. It cannot verify the translator.

## Remaining work

1. Connect the signed and unsigned 32-bit input chunks and the three
   visit counters to the byte operations in a single execution. Carry
   that state through polynomial operations, sampling and key expansion.
2. Relate the intermediate constructor, retry, budget and publication
   operations to the existing ownership and signing proofs, including
   failed allocations and disposal.
3. Establish the translation from a formal C semantics, or validate the
   translation independently. Bulk library operations currently use
   contracts. Provider handles and the allocator are abstract.
4. Analyze a specified compiler, binary and hardware target separately
   before drawing conclusions about instruction timing or physical erasure.
