import HintArray

/-! Each line contains a width and the four synthetic coefficient vectors.
    Emit one status byte and all suffix bytes, including failures. -/
open LatticePost.Reference.CSource
open Recovery (Mode layout)
open HintLoop

private def sample (m : Mode) (line : String) : IO Unit := do
  let mut xs : Array Int := #[]
  for token in line.trim.splitOn " " do
    let some x := token.toInt? | throw (IO.userError "bad integer")
    xs := xs.push x
  let z := (layout m).count
  let n := (params m).rows*256
  if xs.size != 1+2*z+2*n then throw (IO.userError "bad vector length")
  let result := fast m xs[0]!.toNat (fun i => xs[1+i.val]!) (fun i => xs[1+z+i.val]!)
    (fun i => xs[1+2*z+i.val]!) (fun i => xs[1+2*z+n+i.val]!)
  let mut data := ByteArray.empty.push result.1.toNat.toUInt8
  for b in result.2 do
    data := data.push b.val.toUInt8
  (← IO.getStdout).write data

def main (args : List String) : IO Unit := do
  let m ← match args with
    | ["44"] => pure Mode.small
    | ["65"] => pure Mode.large
    | _ => throw (IO.userError "expected 44 or 65")
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    sample m line
