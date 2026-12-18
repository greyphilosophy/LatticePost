import WriterModes
import WriterArray

/-! Run the extracted individual operations on the same public patterns as
    writer_path.c. Include bytes on either side of the destination interval. -/
open LatticePost.Reference.CSource.Writer
open LatticePost.Reference.CSource.Recovery (layout44 layout65)

private def word (test i : Nat) := match test with
  | 0 => 0
  | 1 => 4294967295
  | _ => 2147483648 ||| (i*65537 + 37*i*i + 17)

private def output (test len base size n bits : Nat) : IO Unit := do
  let a : Memory := fun k =>
    if test ≠ 3 ∧ base ≤ k ∧ k < base+size then 0
    else Fin.ofNat 256 (1+(29*k+13)%255)
  let buf := Array.ofFn fun k : Fin len => a k.val
  let result := writeArray base bits (n := n) (fun j => word test j.val) 0 buf
  let mut bytes := ByteArray.empty
  for byte in result do
    bytes := bytes.push byte.val.toUInt8
  (← IO.getStdout).write bytes

def main (args : List String) : IO Unit := do
  for test in List.range 4 do
    match args with
    | ["44"] =>
      output test layout44.signatureBytes M44.SEED M44.Z_BYTES M44.Z M44.Z_BITS
      output test (64+M44.HIGH_BYTES+8) 64 M44.HIGH_BYTES M44.W M44.HIGH_BITS
    | ["65"] =>
      output test layout65.signatureBytes M65.SEED M65.Z_BYTES M65.Z M65.Z_BITS
      output test (64+M65.HIGH_BYTES+8) 64 M65.HIGH_BYTES M65.W M65.HIGH_BITS
    | _ => throw (IO.userError "expected 44 or 65")
