import LifeInstall

/-! Exercise the generated constructor on public reply schedules.
    The byte-level expansion has its own independent KeyCases run. -/
open LatticePost.Reference.CSource
open Lifetime

private def letter : Action → String
  | .allocate => "K"
  | .scratch => "R"
  | .generate => "G"
  | .readPublic => "P"
  | .readPrivate => "S"
  | .expand => "E"
  | .freePair => "F"
  | .freeRaw => "W"
  | .freeKey => "D"
  | .clear | .capacity | .install | .publish => ""

private def checkCase (m : Recovery.Mode) (args : List Int) : IO Unit := do
  let [w,delta,budget,mask,p,u,s,v,fault] := args | throw (IO.userError "wrong field count")
  let len := (Recovery.layout m).publicBytes
  let x : Input := ⟨w == 1,(len+delta).toNat,budget.toNat⟩
  let e : Provider := ⟨mask.toNat.testBit 0,mask.toNat.testBit 1,mask.toNat.testBit 2,
    p,(len+u).toNat,s,(privateBytes m+v).toNat⟩
  let pk : Recovery.Buffer := List.replicate len 7
  let r := construct m x e pk (!(1 ≤ fault && fault ≤ 3))
    (if fault == 4 || fault == 5 then none else some ())
  let expected := if !x.writable then none else if r.handle.isSome then some pk
    else some (Recovery.zeros x.len)
  if r.out != expected then throw (IO.userError "incorrect public output")
  let ops := r.calls ++ if r.handle.isSome then [.freeKey] else []
  if replay e vacant ops != some vacant then throw (IO.userError "invalid cleanup")
  let events := String.join (ops.map letter)
  let events := if events.isEmpty then "-" else events
  IO.println s!"{r.handle.isSome.toNat} {(r.handle.map Handle.left).getD 0} {events}"

def main (args : List String) : IO Unit := do
  let m ← match args with
    | ["44"] => pure Recovery.Mode.small
    | ["65"] => pure Recovery.Mode.large
    | _ => throw (IO.userError "expected mode 44 or 65")
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some words := (line.trim.splitOn " ").mapM String.toInt? |
      throw (IO.userError "invalid schedule")
    checkCase m words
