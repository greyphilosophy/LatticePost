import CandidateFinish

/-! Public patterns shared with candidate_path.c. The seed is a byte
    pattern. There are no cryptographic keys or signer inputs here. -/
open LatticePost LatticePost.Reference.CSource
open Recovery (Mode capacity layout span)
open Candidate

private def digit (x : Nat) := Char.ofNat (if x < 10 then 48+x else 87+x)
private def hex (xs : List Stream.Byte) :=
  String.mk (xs.flatMap fun b => [digit (b.val/16),digit (b.val%16)])

private def casesFor (m : Mode) (i : Wire.ProfileId) : IO Unit := do
  let tag := Wire.code i
  let a : Seeded.Bytes (capacity m i) := fun j => Fin.ofNat 256 (13*j.val+7)
  let (remaining,lo) := prepare m i a
  if !(List.ofFn remaining).all (· == 0) then throw (IO.userError "encoder overflow")
  IO.println s!"{tag} lower {String.intercalate "," ((List.ofFn lo).map toString)}"
  for test in List.range 5 do
    let z : Candidate.Vector m := fun j =>
      let base := lo j
      if test == 1 then base + span m i - 1
      else if test == 2 && j.val == 0 then base-1
      else if test == 3 && j.val+1 == (layout m).count then base + span m i
      else base
    if h : ∀ j, -2*8380417 ≤ z j ∧ z j ≤ 2*8380417 then
      let t : Trial m := ⟨z,h,fun j => Fin.ofNat 256 (17*j.val+9),
        fun _ => 0,[test == 4],true⟩
      IO.println s!"{tag} {test} {attempt m lo (span m i) t} {hex (packet m i a t)}"
    else throw (IO.userError "public fixture outside trial bounds")

def main (args : List String) : IO Unit := do
  let m ← match args with
    | ["44"] => pure Mode.small
    | ["65"] => pure Mode.large
    | _ => throw (IO.userError "Expected 44 or 65")
  for i in List.finRange 33 do casesFor m i
