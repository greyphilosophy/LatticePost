# Can an honest signer fill the largest payload?

For tag 255, a valid packet can be decoded, but even a full 64-bit
attempt counter leaves a very small probability that the modeled
signer produces one.

| Mode | Payload | At most 131,072 attempts | At most 2⁶⁴−1 attempts |
| --- | ---: | ---: | ---: |
| 44 | 1,152 bytes | < 2⁻¹⁸³ | < 2⁻¹³⁶ |
| 65 | 1,440 bytes | < 2⁻⁸¹ | < 2⁻³⁴ |

The [Lean statements](../proofs/LargestProfiles.lean) quantify over each
fixed modeled key, hash source and payload. They count full private byte
tapes, including unused suffixes. The probability interpretation assumes
fresh independent uniform private bytes. The results need no randomness
assumption for the fixed hash source. The proofs give upper bounds on
honest release. They provide no estimate of the work required to forge a
signature. No tag or signer behavior changes.

## Why the source can be fixed

A successful trial uses exactly $k$ distinct signed positions. Changing
the order of the same signed positions leaves the response unchanged.
[SparseChoices](../proofs/SparseChoices.lean) checks this statement, and
[SupportVolume](../proofs/SupportVolume.lean) counts at most
$2^k {256 \choose k}$ patterns. Each fixed pattern permits at most
$W^d$ masks inside the response intervals of width $W$, since the
response shift is then fixed. Taking their union also covers challenges
selected as a function of the mask. A released trial therefore has
probability at most

$$
2^k {256 \choose k} \left(\frac{W}{W+2\beta}\right)^d.
$$

[DrawVolume](../proofs/DrawVolume.lean) counts the actual private
buffers. A short draw contributes zero. [Ceiling44](../proofs/Ceiling44.lean)
and [Ceiling65](../proofs/Ceiling65.lean) instantiate the release bound
for all profiles. [CapVolume](../proofs/CapVolume.lean) multiplies by the
attempt cap to bound the chance of at least one release, preserving the
stop-on-fatal behavior. The table uses exact integer comparisons.

Other [completion estimates](completion.md) average over the setup or
model a random challenge table. They can be substantially tighter under
their additional hypotheses. Keep the experiment and denominator with
each number.
