# Mode 65 from a trial to a verified packet

[Call65](../proofs/Call65.lean) proves that a modeled sequential call reporting
a signature has all three properties below, regardless of its start cursor,
remaining budget or requested cap.

* The serialized signature has 3,309 bytes.
* Decoding those bytes at the supplied profile tag returns exactly the
  original payload and signature.
* The separate ordinary byte judge accepts the framed payload and signature
  with the corresponding public key. This judge never calls the recovery
  decoder.

[Packed65](../proofs/Packed65.lean) connects the radix and bit-packing loops
to the wire format. Its recovery equality also covers parse failure.
[Machine65](../proofs/Machine65.lean) connects the fixed 1,325-word mask draw,
the matrix product and the 256-byte challenge input to the arithmetic model.
[Finish65](../proofs/Finish65.lean) checks the final predicates on responses,
residuals and hints. A short draw stops the call. An ordinary rejection can
retry within the remaining budget. See [signer accounting](signer-accounting.md).

The theorem quantifies over a matrix, a short witness, a public seed and a
single consistent hash source. The public key is computed from the same
matrix and witness. No probability assumption is needed for this implication.
It does not prove that a valid call will succeed, that a concrete provider
implements the source, or that a compiler preserves the modeled operations.

[Call44](../proofs/Call44.lean) proves the corresponding 2,420-byte result with
explicit agreement of challenge expansion on successful draws.
The [strict verification results](expanded-keys.md#verification-without-a-fallback-challenge)
derive the challenge from the parsed signature in both modes, including
when the verifier reads a longer prefix. Both proof chains are checked by `sh proofs/check.sh`. The executable wire checks are
available through `sh proofs/check.sh --wire`.

## Hint bytes and discarded responses

[HintScan](../proofs/HintScan.lean) follows the cumulative weight, overflow
flag, masked OR at each candidate position, and the last write to each row
endpoint. [HintBytes](../proofs/HintBytes.lean) proves the concatenated
slot and endpoint list is canonical for every in-range weight and models
the clearing mask over the entire suffix.

[HintFinish](../proofs/HintFinish.lean) specializes the loop equations to
the final coefficient checks. On success, prepending the seed gives exactly
the serialized signature used above. On rejection the modeled suffix is
2,388 zero bytes for mode 44 or 3,261 zero bytes for mode 65. The theorem
concerns the response and hint area only. It makes no claim about erasure
of the seed, scratch space, or physical memory.
