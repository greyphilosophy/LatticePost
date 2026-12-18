import KeyDecode
import PolyProducts

/-! The two comparisons per output coefficient and the sticky error
    flag. The header models CRYPTO_memcmp by equality of its byte slices. -/
namespace LatticePost.Reference.CSource.Expansion
open CValue Transform
open Seeded (Bytes)

theorem reduceWord (x : Int) (lo : -8380417 ≤ x) (hi : x < 2*8380417) :
    reduce x = (Transform.residue x).val := by
  have h := (CSource.reduceEq x lo hi).2.2
  simp only [Transform.residue]
  omega

theorem pairEq (x : F) (hi : Fin 1024) (lo : Fin 8192) :
    (highBad x.val hi.val = false ∧ lowBad x.val hi.val (lowPart lo.val) = false) ↔
      Key.parts x hi lo := by
  have h : add32 x.val 4095 = x.val+4095 := by unfold add32; omega
  have t : mul32 8192 hi.val = 8192*hi.val := by unfold mul32; omega
  simp [highBad,lowBad,lowPart,h,t,Key.parts]

theorem lowEq (x : Int) (hi : Fin 1024) (lo : Fin 8192)
    (range : 0 ≤ x ∧ x < 8380417) (parts : Key.parts (Transform.residue x) hi lo) :
    storeLow (lowPart lo.val) = (Transform.residue (x - 8192*((x+4095)/8192))).val := by
  have eq := ((Key.partsIff _ _ _).mp parts).2
  rw [eq]
  have val : lowPart (Key.bottom (Transform.residue x)).val = x - 8192*((x+4095)/8192) := by
    simp only [lowPart,Int.ofNat_eq_coe,Key.bottom,Key.top,Transform.residue]
    omega
  rw [storeLow,reduceWord _ (by unfold lowPart; rw [Int.ofNat_eq_coe]; omega)
    (by unfold lowPart; rw [Int.ofNat_eq_coe]; omega),val]

def flags (init : Bool) (xs : List Bool) :=
  xs.foldl (fun bad bit => bad ||| bit.toNat) init.toNat

theorem clean (init : Bool) (xs : List Bool) :
    flags init xs = 0 ↔ init = false ∧ ∀ b ∈ xs, b = false := by
  have merge (a b : Bool) : a.toNat ||| b.toNat = (a || b).toNat := by
    cases a <;> cases b <;> rfl
  induction xs generalizing init with
  | nil => simp [flags]
  | cons b xs ih =>
    rw [flags,List.foldl_cons,merge,← flags]
    apply (ih (init || b)).trans
    rw [Bool.or_eq_false_iff]
    simp [and_assoc]

def mismatch {n : Nat} (x y : Bytes n) := decide (List.ofFn x ≠ List.ofFn y)

theorem mismatchEq {n : Nat} (x y : Bytes n) : mismatch x y = false ↔ x = y := by
  simp [mismatch]
  constructor
  · intro h
    exact funext fun i => by
      have eq := congrArg (fun xs => xs[i.val]?) h
      simpa [List.getElem?_ofFn,i.isLt] using eq
  · intro h; rw [h]

theorem allOfFn {n : Nat} {α : Type} (f : Fin n → α) (p : α → Prop) :
    (∀ a ∈ List.ofFn f, p a) ↔ ∀ i, p (f i) := by
  simp [List.mem_ofFn]

variable {d : Key.Layout}

def Valid (b : Key.Blocks d) := ∀ i, (b.small i).val ≤ 2*d.eta

def check (b : Key.Blocks d) (digest : Bytes 64) (bad : Nat → Bool) (x : Fin d.m → Nat) :=
  let earlier := mismatch b.rho b.publicSeed || mismatch b.tr digest
  let shorts := List.ofFn fun i => bad (b.small i).val
  let rows := (List.ofFn (id : Fin d.m → Fin d.m)).flatMap fun i =>
    [highBad (x i) (b.high i).val,lowBad (x i) (b.high i).val (lowPart (b.low i).val)]
  decide (flags earlier (shorts ++ rows) = 0)

theorem checkEq (b : Key.Blocks d) (src : Wire.Source) (rel : Key.Relation d)
    (bad : Nat → Bool) (x : Fin d.m → Nat)
    (short : ∀ t, bad t = false ↔ t ≤ 2*d.eta)
    (matchRow : Valid b → ∀ j, x j = (rel (Key.extract b.small) j).val) :
    check b (Key.hashPK src (Key.pk b)) bad x = true ↔ Key.checks src rel b := by
  simp only [check,decide_eq_true_eq,clean,Bool.or_eq_false_iff,mismatchEq,List.forall_mem_append,
    allOfFn,List.forall_mem_flatMap,List.forall_mem_cons,List.not_mem_nil, false_implies, forall_const,
    and_true,id_eq,short,Key.checks]
  constructor
  · rintro ⟨⟨rho,tr⟩,valid,split⟩
    refine ⟨rho,tr,valid,fun j => ?_⟩
    have h := split j
    rw [matchRow valid] at h
    exact (pairEq _ _ _).mp h
  · rintro ⟨rho,tr,valid,split⟩
    refine ⟨⟨rho,tr⟩,valid,fun j => ?_⟩
    rw [matchRow valid]
    exact (pairEq _ _ _).mpr (split j)

#print axioms lowEq
#print axioms checkEq
end LatticePost.Reference.CSource.Expansion
