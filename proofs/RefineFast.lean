import RefineScan

/-! A linear byte pass for the executable comparison. Fuse updates with
    logging, preserving the values, addresses, carry and failure prefix. -/
namespace LatticePost.Reference.CSource.Refine
open Typed Recovery
open Stream (Byte)
open Seeded (Bytes)
set_option maxHeartbeats 1200000

def batch (k : Nat) : Addr → Buffer → Nat → Buffer × Nat × Log
  | _,[],c => ([],c,[])
  | p,x::xs,c =>
    let q := update c k x.val
    let y := Fin.ofNat 256 q.1
    let r := batch k (shift p 1) xs q.2
    (y::r.1,r.2.1,pair p x y ++ r.2.2)

theorem batchEq (k : Nat) (p : Addr) {b : Nat} (xs : Bytes b) (c : Nat) :
    batch k p (List.ofFn xs) c =
      (List.ofFn (bytes k xs c).1,(bytes k xs c).2,pass k p xs c) := by
  induction b generalizing p c with
  | zero => rfl
  | succ b ih =>
    rw [List.ofFn_succ,batch,bytes,pass]
    simp only [ih,List.ofFn_succ]
    rfl

theorem materialize {b : Nat} (xs : Bytes b) : Wire.front b (List.ofFn xs) = xs := by
  funext j
  simp [Wire.front]

def fastAdvance {b : Nat} (k w : Nat) (p : Addr) (prev : Plan b) (row : Int × Log) : Plan b :=
  match prev.result.1 with
  | none => prev
  | some xs =>
    let z := row.1
    let mag := magnitude z
    let pre := [Decision.negative (decide (z < 0)),.zero (decide (mag = 0))]
    if reject mag k w then
      ⟨(none,prev.result.2 ++ if mag = 0 then pre else pre ++ [.outside true]),row.2 :: prev.rows⟩
    else
      let r := batch k p (List.ofFn xs) (firstCarry z mag k w)
      let ds := pre ++ [.outside false,.positive (decide (z > 0)),.overflow (decide (r.2.1 ≠ 0))]
      ⟨(if r.2.1 = 0 then some (Wire.front b r.1) else none,prev.result.2 ++ ds),
        (row.2 ++ r.2.2) :: prev.rows⟩

theorem fastAdvanceEq {b : Nat} (k w : Nat) (p : Addr) (prev : Plan b) (z : Int) (reads : Log) :
    fastAdvance k w p prev (z,reads) = advance k w p z reads prev := by
  simp only [fastAdvance,advance,roundOps,Recovery.step,batchEq,materialize]
  cases prev.result.1 with
  | none => rfl
  | some xs =>
    cases hz : reject (magnitude z) k w with
    | true => simp
    | false =>
      by_cases h : (bytes k xs (firstCarry z (magnitude z) k w)).2 = 0 <;> simp [h,cacheEq]

def fastWalk (b k w : Nat) (p : Addr) {n : Nat} (z : Fin n → Int) (f : Fin n → Log) : Plan b :=
  (List.ofFn (fun i => (z i,f i))).reverse.foldl (fastAdvance k w p) ⟨(some (fun _ => 0),[]),[]⟩

@[csimp] theorem compileWalk : @walk = @fastWalk := by
  funext b k w p n z f
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih]
    simp only [fastWalk,List.ofFn_succ,List.reverse_cons,List.foldl_append,List.foldl_cons,
      List.foldl_nil,fastAdvanceEq]

#print axioms batchEq
#print axioms fastAdvanceEq
#print axioms compileWalk
end LatticePost.Reference.CSource.Refine
