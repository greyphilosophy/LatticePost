# Signer ownership and cleanup

A successful call to `lp_new` hands one signer to the caller. The caller
keeps it through sequential signing calls and must eventually pass it to
`lp_free`. A fatal signing error sets the remaining allowance to zero.
**The disabled signer still needs to be freed.**

## What happens on each path

| Path | Public result | Cleanup requested by the reference |
| --- | --- | --- |
| No public output pointer | Null signer | No allocations or writes |
| Wrong capacity or zero budget | Null signer, writable range cleared | No allocations |
| Any allocation or generation failure | Null signer, writable range cleared | Free provider pair, clear-free raw buffer, clear-free signer, including null arguments |
| Failed export, wrong reported length or failed expansion | Same failure result | Same three calls in the same order |
| Successful creation | Public key copied, requested budget installed | Free provider pair and clear-free raw buffer. The caller retains the signer |
| Invalid signing request or empty budget | No draw | No workspace requested |
| Workspace allocation or preparation failure | Error, zeroed writable output, disabled key | Clear-free workspace, including a null allocation result |
| Ordinary retry | One charge | Cleanse the trial buffer, then the high part of the hash input |
| Final exit after workspace request | Signature on success, zeroed writable range on failure | One workspace clear-free call |

The first three acquisition requests occur before the C expression that
tests all three handles. Thus a failed signer allocation can still leave a
raw buffer and a provider pair to release. The public and private exports
short-circuit in order. Each requires a return code of one and an exact
reported length before the next step.

## Proof map

- [LifeSource](../proofs/LifeSource.lean) is generated from both builds by
  [source_lifetime.py](../tests/source_lifetime.py). The translator checks
  the destructor, parameter types, algorithm, call arguments and exit order.
  It represents the C local `ok` by two continuations. Both perform the
  unconditional pair and raw cleanup before taking their distinct exits.
- [LifeControl](../proofs/LifeControl.lean) interprets that tree. The
  `order` and `memoryEq` theorems give the complete constructor call
  sequence, public output and budget as functions of its inputs.
- [LifeOwn](../proofs/LifeOwn.lean) replays the operations against a
  separate ownership check. A slot distinguishes no pending request, a
  null result and a live result. An export needs live handles. Cleanup
  consumes the pending slot. Only the signer survives success. Appending
  the caller's destructor leaves all three slots vacant.
- [LifeInstall](../proofs/LifeInstall.lean) proves the exact conditions
  for a returned handle. It connects the reported sizes, actual exported
  bytes and [expanded state](keys.md) to `Caller.Correct` in both modes.
  Apply `Caller.release` to `installed44` or `installed65` to obtain the
  verification result using the returned handle's public bytes.
- [LifeWork](../proofs/LifeWork.lean) relates the workspace operations to
  the two-budget signing receipt. Its check forbids another draw until
  both retry cleanups have occurred. An error or successful release can
  go directly from the last draw to workspace disposal.
- [LifeSession](../proofs/LifeSession.lean) composes finite lists of calls.
  From an initial cursor of zero, draws used plus remaining allowance never
  exceed the constructor budget. After an error the rest of the list
  requests no new workspace. The theorem assumes a single owner who
  supplies the final destructor call. It does not enforce caller behavior.

## What an observer can see

[LifePaired](../proofs/LifePaired.lean) compares two constructor runs
given the same input sizes, budget, public bytes and allocation and
export replies. If both return a handle or both fail, all modeled
constructor branch decisions, calls, public output and returned budgets
agree. Expansion is one decision here. Its internal coefficient comparison
order is covered [separately](keys.md#observable-behavior).

For signing calls with successful preparation, `signedHistory` adds
the workspace requests and cleanup sequence to the existing paired
recovery result. It still assumes matching reached failure stages or
trial classifications and compatible provider replies. These assumptions
leave open any information carried by rejection counts or failure classes.
No result here establishes compiler preservation or hardware constant time.

## C evidence and trust boundary

The [WP overlay](latticepost.c.acsl) places ghost markers next to the
allocation and disposal calls. The markers track which calls the C control
flow reaches. WP also checks separation of a returned signer from the
caller output and preservation of **every public-key byte** across matrix
expansion, key expansion and signing. The signing proof carries that fact
through the retry loop, recovery and publication.

The [allocator contracts](include/allocation_model.h) assume fresh,
usable, disjoint storage or null. The ownership model tracks logical
slots. The C tests check actual pointer identity and sizes on the public
fixtures. Neither mechanism verifies allocator internals, aliasing in
arbitrary clients, or physical overwriting of released memory.
The [memory proof](memory.md) connects the ownership protocol to block extents and permissions, including the loss
of read access on disposal. The mapping from Clang expressions and C
effects to Lean still requires review.

## Reproduction

Use the [verification commands](README.md#reproduce). The wire suite runs
the following public fixtures in both modes.

- [Constructor comparison](../tests/lifetime_path.py) runs 246 schedules
  per mode. Eight allocation patterns crossed with output availability,
  three lengths and two budgets give 96 cases. The two export reply and
  length combinations give 144 more. Six cases use the maximum 64-bit
  budget and exercise success, first or last matrix hash failure, digest
  failure, matrix shortage and a digest mismatch. The [C harness](../tests/lifetime_path.c)
  also checks buffer guards, cleanup arguments and the number of hash
  calls. [Lean](../tests/LifeCases.lean) takes the expansion outcome as
  input. A separate [key test](../tests/key_path.py) checks the arrays.
- [Signing comparison](../tests/caller_path.py) checks 72 schedules
  including the exact order of workspace allocation, draws, retry
  cleanups and final disposal. The [test build](../tests/reference.c)
  checks the workspace pointer and lengths before forwarding cleanup.
  It also checks that a subsequent call on a disabled handle makes no
  further workspace request.
