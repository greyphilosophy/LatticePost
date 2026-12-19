import RefineFinishArray

/-! Each line contains a width and the four synthetic coefficient vectors.
    Emit one status byte and all suffix bytes, including failures. -/
open LatticePost.Reference.CSource
open Recovery (Mode layout)
open HintLoop

private def record (a : ByteArray) (kind : UInt8) (j v : Nat) :=
  (((a.push kind).push j.toUInt8).push (j/256).toUInt8).push v.toUInt8

private def sample (log : Option IO.FS.Handle) (m : Mode) (line : String) : IO Unit := do
  let mut xs : Array Int := #[]
  for token in line.trim.splitOn " " do
    let some x := token.toInt? | throw (IO.userError "bad integer")
    xs := xs.push x
  let z := (layout m).count
  let n := (params m).rows*256
  if xs.size != 1+2*z+2*n then throw (IO.userError "bad vector length")
  let w := xs[0]!.toNat
  let lo : Candidate.Vector m := fun i => xs[1+i.val]!
  let coeff : Candidate.Vector m := fun i => xs[1+z+i.val]!
  let r : Residual m := fun i => xs[1+2*z+i.val]!
  let v : Residual m := fun i => xs[1+2*z+n+i.val]!
  if let some file := log then
    let ops := Refine.finiteSuffix m ⟨1,0⟩ coeff (markedBits m r v)
      (responsesOK m w lo coeff && residualsOK m r v)
    let mut trace := ByteArray.empty
    for op in ops do
      match op with
      | .load q b => trace := record trace 1 q.offset.toNat b.val
      | .store q b => trace := record trace 2 q.offset.toNat b.val
      | _ => throw (IO.userError "unexpected suffix operation")
    file.write trace
  let result := fast m w lo coeff r v
  let mut data := ByteArray.empty.push result.1.toNat.toUInt8
  for b in result.2 do
    data := data.push b.val.toUInt8
  (← IO.getStdout).write data

def main (args : List String) : IO Unit := do
  let log ← match args with
    | [_,path] => some <$> IO.FS.Handle.mk path .write
    | [_] => pure none
    | _ => throw (IO.userError "expected mode and optional event path")
  let m ← match args.take 1 with
    | ["44"] => pure Mode.small
    | ["65"] => pure Mode.large
    | _ => throw (IO.userError "expected 44 or 65")
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    sample log m line
