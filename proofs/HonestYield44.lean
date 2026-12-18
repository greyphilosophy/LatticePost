import GateCounts
import BoxRate44

/-! All payloads in ML-DSA-44. The actual check sees independent
    offsets and a supplied seed with a fixed distinct-position expansion.
    The same key and matrix are retained across repeated attempts. -/
namespace LatticePost.Completion.Mode44
open PointMass (digits tuples Tuple total bit product)
open Sign44
open Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 90000

structure Job where
  idx : Wire.ProfileId
  msg : Seeded.Bytes (Codec44.capacity idx)

def W (m : Job) := Codec44.width m.idx
def lo (m : Job) : Vector := lower m.idx m.msg
def G (m : Job) := (W m)^1024
def D (m : Job) := (W m+156)^1024
abbrev Key := Tape × Matrix

structure Draw where
  v : Sign44.Seeds
  c : Challenge
  distinct : (c.val.map Prod.fst).Nodup

theorem range (m : Job) : 511 ≤ W m ∧ W m ≤ 8380417 :=
  ⟨widths.1 m.idx,(by decide +kernel : ∀ i, Codec44.width i ≤ 8380417) m.idx⟩

theorem boxed (m : Job) (d : Mask (W m)) :
    inBox (W m) (lo m) (box (lo m) d) := by
  intro i
  dsimp only [box]
  omega

theorem norm (m : Job) (d : Mask (W m)) :
    ∀ j, -130993 ≤ box (lo m) d j ∧ box (lo m) d j ≤ 130993 := by
  intro j
  let digit := Codec44.digits m.idx m.msg j
  have lt := digit.isLt
  unfold Wire.radix at lt
  have h := Codec44.digitBound digit.val (Wide.halfRadix m.idx) (Codec44.width m.idx)
    (box (lo m) d j) (Int.natCast_pos.mpr (Codec44.intervals m.idx).1)
    (by omega) (by omega) (boxed m d j)
  rw [← Int.natCast_mul] at h
  have := (Codec44.intervals m.idx).2
  omega

theorem deltaBound (sk : Secrets) (c : Challenge) (i : Fin 1024) :
    -78 ≤ delta sk c i ∧ delta sk c i ≤ 78 :=
  actionSmall _ (sk.first _) _ _

def original (m : Job) (sk : Secrets) (c : Challenge) (d : Mask (W m)) :
    Mask (W m+156) :=
  fun i => ⟨((d i).val+78-delta sk c i : Int).toNat,by have := deltaBound sk c i; omega⟩

theorem oneMask (m : Job) (sk : Secrets) (c : Challenge)
    (x y : Mask (W m)) (h : original m sk c x = original m sk c y) : x = y := by
  funext i
  have e := congrArg Fin.val (congrFun h i)
  have := deltaBound sk c i
  dsimp only [original] at e
  apply Fin.ext
  omega

theorem response (m : Job) (sk : Secrets) (c : Challenge) (d : Mask (W m)) :
    respond (maskAt (lo m) (original m sk c d)) sk c = box (lo m) d := by
  funext i
  have := deltaBound sk c i
  simp only [respond,maskAt,original,box]
  omega

def released (m : Job) (draw : Draw) (k : Key) (x : Mask (W m+156)) :=
  (check k.2 (secret k.1) (fun _ => draw.c) (lo m) x draw.v).isSome = true

def successes (m : Job) (draw : Draw) (k : Key) :=
  total (tuples 1024 (W m+156)).xs (fun x => bit (released m draw k x))

theorem atOriginal (m : Job) (s : Draw) (x : Tape) (a : Matrix) (d : Mask (W m)) :
    released m s (x,a) (original m (secret x) s.c d) ↔ survives (lo m) s.c (x,d) a := by
  have e := residualEq a (secret x) (maskAt (lo m) (original m (secret x) s.c d)) s.c
  rw [response] at e
  simp only [released,check,response,if_pos (boxed m d),e,after,survives,passed,norm m d,implies_true,and_true]
  split <;> simp_all only [Option.isSome_some,Option.isSome_none,Bool.false_eq_true]

theorem gateCap (m : Job) (s : Draw) (k : Key) : successes m s k ≤ G m := by
  have floor := (range m).1
  refine gateUpper (w := W m) (by omega) (lo m)
    (fun x => respond (maskAt (lo m) x) (secret k.1) s.c) ?_ (released m s k) ?_
  · intro x y eq
    funext i
    have e := congrFun eq i
    simp only [respond,maskAt] at e
    apply Fin.ext; omega
  · intro x ok
    simp only [released,check] at ok
    split at ok
    · assumption
    · contradiction

/-- The denominator is the number of setups times D. The factor G/D is the gate
    probability, and the inequality supplies at least 286 per thousand of it. -/
theorem singleAttempt (m : Job) (s : Draw) :
    (product keySet matrices).xs.length * 286 * G m ≤ total (product keySet matrices).xs (successes m s) * 1000 := by
  unfold G
  refine gateLower keySet (tuples 1024 (W m)) matrices (survives (lo m) s.c)
    (successes m s) (boxRate (w := W m) (lo m) (range m).1 (range m).2 s.c s.distinct) ?_
  intro x a
  have h := subsetSum (tuples 1024 (W m)) (tuples 1024 (W m+156))
    (original m (secret x) s.c) (oneMask m (secret x) s.c)
    (fun d => bit (released m s (x,a) d)) (by intro d; dsimp only [bit]; split <;> decide)
  simp only [atOriginal] at h
  unfold successes
  exact h

theorem repeated (m : Job) (cs : List Draw) :
    (product keySet matrices).xs.length * 286 * wins (D m) (G m) (D m-G m) cs.length ≤
      total (product keySet matrices).xs (fun k => firstHit (D m) (successes m) k cs) * 1000 :=
  sequenceBound (product keySet matrices).xs (D m) (G m) (successes m) (gateCap m) (singleAttempt m) cs

theorem rational (m : Job) (cs : List Draw) :
    (product keySet matrices).xs.length * 286 * (cs.length*G m*(D m)^cs.length) ≤
      (D m+cs.length*G m) *
        (total (product keySet matrices).xs (fun k => firstHit (D m) (successes m) k cs) * 1000) :=
  rationalBatch (product keySet matrices).xs (D m) (G m) (successes m)
    (Nat.pow_le_pow_left (Nat.le_add_right _ _) _) (gateCap m) (singleAttempt m) cs

#print axioms atOriginal
#print axioms gateCap
#print axioms singleAttempt
#print axioms repeated
#print axioms rational
end
end LatticePost.Completion.Mode44
