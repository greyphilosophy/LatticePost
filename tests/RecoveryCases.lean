import MemoryRecovery
open LatticePost.Reference.CSource.Typed

/-! Drive the proved model on public fixtures. Output includes the exact
    framed bytes supplied to verify and every short-circuit decision. -/
open LatticePost LatticePost.Reference.CSource.Recovery

private def digit (x : Nat) := Char.ofNat (if x < 10 then 48+x else 87+x)
private def hexBytes (xs : Buffer) :=
  String.mk (xs.flatMap fun b => [digit (b.val/16),digit (b.val%16)])

private def call : Call → String
  | .load _ _ => "K"
  | .allocate => "A"
  | .init => "I"
  | .verify _ bytes => "V" ++ hexBytes bytes
  | .copy => "C"
  | .freeContext => "D"
  | .freeKey => "F"
  | .cleanse => "W"

private def decision : Decision → Char
  | .negative b => if b then 'N' else 'n'
  | .zero b => if b then 'Z' else 'z'
  | .outside b => if b then 'X' else 'x'
  | .positive b => if b then 'P' else 'p'
  | .overflow b => if b then 'O' else 'o'

def main (args : List String) : IO Unit := do
  for file in args do
    let raw ← IO.FS.readBinFile file
    let byte : Nat → Nat := fun n => raw[n]!.toNat
    let word : Nat → Nat := fun n => byte n + 256 * byte (n+1)
    let m := if byte 0 == 44 then Mode.small else Mode.large
    let e : Provider := ⟨byte 3 != 0,byte 4 != 0,(byte 5 : Int) - 1,
      fun _ _ _ _ => (byte 6 : Int) - 1⟩
    let pk := if byte 2 == 1 then none else some (zeros (word 7))
    let xs := if byte 2 == 2 then none else some
      ((raw.extract 11 raw.size).data.toList.map fun b => b.toFin)
    let r := Control.execute m e raw[1]!.toFin pk xs (byte 2 != 3) (word 9)
    -- The C harness repeats each case with adjacent public buffers in both orders.
    let pn := word 7
    let sn := raw.size - 11
    let len := word 9
    for rev in [false,true] do
      let pos := 1 + (if rev then sn else pn)
      let key := if rev then pos + len else 1
      let sig := if rev then 1 else pos + len
      let ptr := fun (missing k : Nat) => if byte 2 == missing then null else (⟨1,k⟩ : Addr)
      let x : Request := ⟨m,raw[1]!.toFin,⟨ptr 1 key,pn⟩,⟨ptr 2 sig,sn⟩,⟨ptr 3 pos,len⟩⟩
      let a : Chunk := fun q =>
        let k := q.offset.toNat
        if key ≤ k ∧ k < key + pn then 0
        else if sig ≤ k ∧ k < sig + sn then byte (11 + (k-sig))
        else 165
      -- Materialize the call once before applying its update to many addresses.
      let report := x.run e a
      let pub := publication x report
      unless report.status == r.status && pub.length == len do
        throw (IO.userError "Recovery status or write length mismatch")
      let b := x.dst.commit a pub
      unless x.dst.peek b == r.output && x.pk.peek b == pk && x.sig.peek b == xs do
        throw (IO.userError "Adjacent memory mismatch")
      unless b ⟨1,0⟩ == 165 && b ⟨1,1+pn+sn+len⟩ == 165 do
        throw (IO.userError "Changed guard")
      if byte 2 == 3 then
        unless read b ⟨1,pos⟩ len == List.replicate len 165 do
          throw (IO.userError "Null output changed")
    let out := (r.output.map hexBytes).getD "-"
    let calls := String.join (r.calls.map call)
    IO.println s!"{r.status}|{out}|{calls}|{String.mk (r.decisions.map decision)}"
