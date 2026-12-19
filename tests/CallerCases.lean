import LifeWork

/-! Replay the caller using a public signature, a scheduled number of
    rejected draws and the specified external outcomes. The arithmetic of
    a draw is tested separately by PolyCases. -/
open LatticePost LatticePost.Reference.CSource
open Recovery (Buffer Mode layout capacity zeros)

private def letter : Lifetime.Work.Op → String
  | .request ok => if ok then "A" else "N"
  | .draw => "B"
  | .wipeTrial => "T"
  | .wipeHash => "H"
  | .close => "F"

private def check (m : Mode) (pk sig : Buffer) (retries fault : Nat) (reply : Int) :
    IO Unit := do
  let i : Wire.ProfileId := 0
  let msg : Seeded.Bytes (capacity m i) := fun j => Fin.ofNat 256 (13*j.val+7)
  let provider : Recovery.Provider := ⟨true,true,1,fun _ _ _ _ => reply⟩
  let trial : Caller.Trial 1 := fun bytes =>
    if (bytes 0).val == 0 then some (false,[])
    else if fault == 6 then none
    else some (true,sig)
  let draws : Nat → Caller.Draw 1 := fun j =>
    let final := j == retries
    ⟨if final && fault == 3 then 0 else 1,fun _ => if final then 1 else 0,
      !(final && fault == 4),!(final && fault == 5),provider⟩
  let left := if fault == 8 then retries else 8
  let cap := if fault == 7 then retries else 6
  let r := Caller.sign m i msg pk trial draws (fault != 1) (fault != 2) 0 left cap
  let expected := if r.status == 1 then sig else zeros (layout m).signatureBytes
  if r.output != some expected then throw (IO.userError "unexpected output buffer")
  let visits := (List.range r.used).filter fun j =>
    (Caller.step m i msg pk trial (draws j)).report.isSome
  let input := Caller.input m i msg (fault != 1) (fault != 2)
  let ops := Lifetime.Work.calls m input (Caller.tape m i msg pk trial draws) 0 left cap
  let history := if ops.isEmpty then "-" else String.join (ops.map letter)
  IO.println s!"{r.status} {r.used} {r.left} {visits.length} {history}"

def main (args : List String) : IO Unit := do
  let [mode,file] := args | throw (IO.userError "expected mode and public fixture")
  let m := if mode == "44" then Mode.small else Mode.large
  let raw ← IO.FS.readBinFile file
  let size := (layout m).publicBytes
  if raw.size != size+(layout m).signatureBytes then throw (IO.userError "wrong sizes")
  let pk := (raw.extract 0 size).data.toList.map UInt8.toFin
  let sig := (raw.extract size raw.size).data.toList.map UInt8.toFin
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [a,b,c] := line.trim.splitOn " " | throw (IO.userError "expected three controls")
    let some retries := a.toNat? | throw (IO.userError "invalid retry count")
    let some fault := b.toNat? | throw (IO.userError "invalid failure")
    let some reply := c.toInt? | throw (IO.userError "invalid reply")
    check m pk sig retries fault reply
