import KeyAccess
import KeyMatrix
import PolyArrays

/-! Synthetic public fixtures with supplied SHAKE blocks. Cache the
    polynomial arrays across coefficient reads, as in PolyCases. -/
open LatticePost LatticePost.Reference LatticePost.Reference.CSource
open Polynomial Expansion
open LatticePost.Stream (Byte)
open Transform (Index)

private def runCase (d : Key.Layout) (l k sk pk : Nat) (bad : Nat → Bool)
    (word : Nat → Nat) (xs : Array Byte) : IO Unit := do
  let base := sk+pk+64
  if xs.size != base+k*l*1024 || d.n != (l+k)*256 || d.m != k*256 then
    throw (IO.userError "wrong input dimensions")
  let b := decode d (xs.extract 0 sk).toList (xs.extract sk (sk+pk)).toList
  let digest := fun i : Fin 64 => xs[sk+pk+i.val]!
  let mut mat : Array (Array Nat) := #[]
  for i in [:k*l] do
    let some a := Expansion.entry (fun j => xs[base+i*1024+j.val]!) |
      throw (IO.userError "incomplete fixture")
    mat := mat.push (Array.ofFn fun j => (a j).val)
  let matrix := fun (r : Fin k) (c : Fin l) => Arrays.view mat[r.val*l+c.val]!
  let short := Array.ofFn fun i => word (b.small i).val
  let poly := fun (i : Nat) (j : Index) => short[i*256+j.val]!
  let first := Array.ofFn fun c : Fin l => Arrays.forward (poly c.val)
  let rows := Array.ofFn fun r : Fin k =>
    Arrays.dot (matrix r) (fun c => Arrays.view first[c.val]!)
  let x := fun i : Fin d.m =>
    let r := i.val/256
    let j := Fin.ofNat 256 i.val
    combine (Arrays.scaledView rows[r]! j) (poly (l+r) j)
  let out := Access.run b digest bad x
  if out.2.length != d.n+2*d.m then throw (IO.userError "wrong comparison count")
  if !out.1 then
    IO.println "0"
    return
  let second := Array.ofFn fun r : Fin k => Arrays.forward (poly (l+r.val))
  let low := Array.ofFn fun i => storeLow (Expansion.lowPart (b.low i).val)
  let tail := Array.ofFn fun r : Fin k => Arrays.forward fun j => low[r.val*256+j.val]!
  let results := [1] ++ rootTable.toList ++ (List.ofFn digest).map Fin.val ++
    (mat ++ first ++ second ++ tail).toList.flatMap Array.toList
  IO.println (String.intercalate " " (results.map toString))

def main (args : List String) : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let mut xs : Array Byte := #[]
    for token in line.trim.splitOn " " do
      let some x := token.toNat? | throw (IO.userError "invalid digit")
      if h : x < 256 then xs := xs.push ⟨x,h⟩ else throw (IO.userError "invalid byte")
    match args with
    | ["44"] => runCase Key.mode44 4 4 2560 1312 shortBad44 shortWord44 xs
    | ["65"] => runCase Key.mode65 5 6 4032 1952 shortBad65 shortWord65 xs
    | _ => throw (IO.userError "expected mode 44 or 65")
