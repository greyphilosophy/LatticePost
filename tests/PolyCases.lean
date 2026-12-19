import PolyAttempt
import PolyArrays
import HintArray

/-! Run the extracted operations on synthetic public arrays. Cache one
    result per polynomial, as the C scratch buffers do. -/
open LatticePost LatticePost.Reference.CSource
open Polynomial
open Transform (Index)

private def cached (n : Nat) (data : Array (Array Nat)) : Fin n → Words :=
  fun i => Arrays.scaledView data[i.val]!

private def ints {n : Nat} (f : Fin n → Nat) := List.ofFn (fun i => Int.ofNat (f i))

private def runCase (m : Recovery.Mode) (l k : Nat) (xs : Array Int) : IO Unit := do
  let small := m == .small
  let width := if small then 130993 else 524091
  let z := l*256
  let w := k*256
  let base := 2*z+k*z
  if xs.size != base+z+2*w+256 then throw (IO.userError "wrong sample size")
  let values := fun (start : Nat) (j : Index) => xs[start+j.val]!
  let poly := fun start j => (values start j).toNat
  let mat := fun (r : Fin k) (c : Fin l) => poly (2*z+r.val*z+c.val*256)
  let draw := if small then mask44 else mask65
  let y := fun i => draw xs[i]! xs[z+i]!.toNat
  let masks := Array.ofFn fun c : Fin l => Arrays.forward fun j => liftMask (y (c.val*256+j.val))
  let yhat := fun c : Fin l => Arrays.view masks[c.val]!
  let products := Array.ofFn fun r : Fin k => Arrays.dot (mat r) yhat
  let rows := cached k products
  let challenge := Arrays.forward (poly (base+z+2*w))
  let c := Arrays.view challenge
  let times := fun start =>
    let key := Arrays.forward fun j => liftMask (values start j)
    Arrays.product (Arrays.view key) c
  let s1 := Array.ofFn fun i : Fin l => times (base+i.val*256)
  let s2 := Array.ofFn fun i : Fin k => times (base+z+i.val*256)
  let t0 := Array.ofFn fun i : Fin k => times (base+z+w+i.val*256)
  let first := cached l s1
  let second := cached k s2
  let tail := cached k t0
  let zs := Array.ofFn fun i => response (y i.val) (flat first i)
  let rs := Array.ofFn fun i => residual (flat rows i) (flat second i)
  let vs := Array.ofFn fun i => adjustment (flat tail i)
  let out := HintLoop.fast m width (fun i => xs[i.val]!) (fun i => zs[i.val]!)
    (fun i => rs[i.val]!) (fun i => vs[i.val]!)
  let high := if small then Mode44.high else Mode65.high
  let hi := Writer.writeArray 64 (if small then 6 else 4) (fun j => high (flat rows j))
    0 (Array.replicate 832 0)
  let x := poly (2*z)
  let fx := Arrays.forward x
  let ix := Arrays.inverse x
  let px := Arrays.product x (poly (2*z+256))
  let results := rootTable.toList.map Int.ofNat ++ ints (Arrays.view fx) ++
    ints (Arrays.scaledView ix) ++ ints (Arrays.scaledView px) ++
    ints (flat yhat) ++ ints (flat rows) ++ ints c ++
    zs.toList ++ rs.toList ++ vs.toList ++ [Int.ofNat out.1.toNat] ++
    out.2.map (fun b => Int.ofNat b.val) ++ (hi.toList.drop 64).map (fun b => Int.ofNat b.val)
  IO.println (String.intercalate " " (results.map toString))

def main (args : List String) : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let mut xs := #[]
    for token in line.trim.splitOn " " do
      let some x := token.toInt? | throw (IO.userError "invalid coefficient")
      xs := xs.push x
    match args with
    | ["44"] => runCase .small 4 4 xs
    | ["65"] => runCase .large 5 6 xs
    | _ => throw (IO.userError "expected 44 or 65")
