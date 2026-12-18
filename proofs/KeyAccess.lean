import KeyCompare

/-! Comparison sites in expand_key, after matrix and digest setup.
    Keep the sticky error accumulator separate from the observable indices. -/
namespace LatticePost.Reference.CSource.Expansion.Access
open Seeded (Bytes)

inductive Site
  | short (i : Nat)
  | high (i : Nat)
  | low (i : Nat)

abbrev Event := Site × Bool

def trace (d : Key.Layout) : List Site :=
  (List.ofFn fun i : Fin d.n => Site.short i.val) ++
  (List.ofFn (id : Fin d.m → Fin d.m)).flatMap fun i => [.high i.val,.low i.val]

private theorem mapFn {α β : Type} {n : Nat} (f : α → β) (g : Fin n → α) :
    (List.ofFn g).map f = List.ofFn (fun i => f (g i)) := by
  apply List.ext_getElem (by simp)
  intro i h h'
  simp

def execute (init : Nat) (seen : List Site) : List Event → Nat × List Site
  | [] => (init,seen.reverse)
  | (pos,bit)::rest => execute (init ||| bit.toNat) (pos::seen) rest

theorem execution (init : Nat) (seen : List Site) (es : List Event) :
    execute init seen es =
      ((es.map Prod.snd).foldl (fun a bit => a ||| bit.toNat) init,
        seen.reverse ++ es.map Prod.fst) := by
  induction es generalizing init seen with
  | nil => simp [execute]
  | cons e es ih =>
    obtain ⟨pos,bit⟩ := e
    simp [execute,ih]

variable {d : Key.Layout}

def events (b : Key.Blocks d) (bad : Nat → Bool) (x : Fin d.m → Nat) : List Event :=
  (List.ofFn fun i => (Site.short i.val,bad (b.small i).val)) ++
  (List.ofFn (id : Fin d.m → Fin d.m)).flatMap fun i =>
    [(.high i.val,highBad (x i) (b.high i).val),
     (.low i.val,lowBad (x i) (b.high i).val (lowPart (b.low i).val))]

def run (b : Key.Blocks d) (digest : Bytes 64) (bad : Nat → Bool) (x : Fin d.m → Nat) :=
  let earlier := mismatch b.rho b.publicSeed || mismatch b.tr digest
  let out := execute earlier.toNat [] (events b bad x)
  (decide (out.1 = 0),out.2)

theorem result (b : Key.Blocks d) (digest : Bytes 64) (bad : Nat → Bool) (x : Fin d.m → Nat) :
    run b digest bad x = (check b digest bad x,trace d) := by
  simp only [run,check,execution,events,flags,trace,List.map_append,List.map_flatMap,mapFn,
    List.map_cons,List.map_nil,List.reverse_nil,List.nil_append]

theorem independent (b b' : Key.Blocks d) (digest digest' : Bytes 64) (bad : Nat → Bool)
    (x x' : Fin d.m → Nat) : (run b digest bad x).2 = (run b' digest' bad x').2 := by
  rw [result,result]

theorem count (d : Key.Layout) : (trace d).length = d.n + 2*d.m := by
  have pairs (xs : List (Fin d.m)) :
      (xs.flatMap fun i => [Site.high i.val,Site.low i.val]).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]; omega
  simp only [trace,List.length_append,List.length_ofFn,pairs]

theorem modes : (trace Key.mode44).length = 4096 ∧ (trace Key.mode65).length = 5888 := by
  rw [count,count]
  exact ⟨rfl,rfl⟩

#print axioms result
#print axioms independent
#print axioms modes
end LatticePost.Reference.CSource.Expansion.Access
