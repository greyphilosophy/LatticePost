import Mask44

/-! The bounded challenge expansion. This is a count of finite strings,
with no assumption about a particular hash function. -/

namespace LatticePost.Sign44
open PointMass
open Classical
open ClassicalGame (Term)
open Stream (Byte base baseCap tailCount)
open scoped Lean.Grind
noncomputable section

/-- The first eight bytes supply signs. The subsequent 248 bytes are
    candidate indices for 39 signed terms. -/
abbrev Signs := Tuple 8 256
abbrev Chunk := Tuple 248 256

def sign (s : Signs) (i : Nat) := (s ⟨i/8%8,by omega⟩).val / 2^(i%8) % 2 == 1

def insertAt (s : Signs) (xs : List Term) (j : Byte) : List Term :=
  if h : xs.length < 39 ∧ j.val ≤ 217 + xs.length then
    (j,sign s xs.length)::xs.map fun a =>
      if a.1 = j then (⟨217+xs.length,by omega⟩,a.2) else a
  else xs

/-- If 39 accepted indices are reached, the remaining bytes are ignored.
    A short buffer returns none. -/
theorem stable (s : Signs) (xs : List Term) (ok : xs.length = 39) (ys : List Byte) :
    ys.foldl (insertAt s) xs = xs := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [insertAt,ok,ih]

def highByte (j : Byte) := decide (217 < j.val)

theorem rejected (s : Signs) (js : List Byte) (xs : List Term) (cap : xs.length ≤ 39)
    (fail : (js.foldl (insertAt s) xs).length ≠ 39) :
    js.length + xs.length ≤ js.countP highByte + 38 := by
  induction js generalizing xs with
  | nil => simp only [List.foldl_nil] at fail; simp; omega
  | cons j js ih =>
    rw [List.foldl_cons] at fail
    rw [List.countP_cons,List.length_cons]
    have lt : xs.length < 39 := by
      apply Classical.byContradiction
      intro h
      have eq : xs.length = 39 := by omega
      have all := stable s xs eq (j::js)
      rw [List.foldl_cons] at all
      exact fail (congrArg List.length all |>.trans eq)
    have up : (insertAt s xs j).length ≤ 39 := by
      unfold insertAt; split
      · simp only [List.length_cons,List.length_map]; omega
      · exact cap
    have step := ih _ up fail
    unfold insertAt at step
    split at step
    · simp only [List.length_cons,List.length_map] at step
      omega
    · have hh : highByte j = true := by simp only [highByte,decide_eq_true_eq]; omega
      rw [if_pos hh]; omega


def expand (s : Signs) (x : Chunk) : Option Challenge :=
  let ts := (List.ofFn x).foldl (insertAt s) []
  if ok : ts.length = 39 then some ⟨ts,ok⟩ else none

theorem short (s : Signs) (x : Chunk) (bad : expand s x = none) :
    210 ≤ (List.ofFn x).countP highByte := by
  simp only [expand] at bad
  split at bad
  · cases bad
  · rename_i h
    have bound := rejected s (List.ofFn x) [] (by decide) h
    rw [List.length_ofFn,List.length_nil] at bound
    omega

theorem highCap : base highByte 32 ≤ 1434 := by
  apply baseCap (k := 38) _ _ (by decide) (fun x => ⟨x.val-218,by omega⟩)
  intro x y a b h
  simp only [highByte,decide_eq_true_eq] at a b
  apply Fin.ext
  have e := congrArg Fin.val h
  simp only at e
  omega


/-- For any sign bytes and a uniform index string, before selection by a
    strategy. A union bound over the complete 32-byte seed space is below. -/
theorem shortCount (s : Signs) :
    total (tuples 248 256).xs (fun x => bit (expand s x = none)) * 2^433 ≤ 256^248 := by
  refine tailCount highByte 32 (n := 248) (k := 210) (bits := 433) (cap := 1434)
    (by decide) highCap (by decide +kernel) _ ?_ ?_
  · intro x; unfold bit; split <;> decide
  · intro x h
    unfold bit at h
    split at h
    · exact short _ _ (by assumption)
    · exact False.elim (h rfl)

/-- Count seed/index-string pairs with an incomplete challenge. Dividing by
    the number of possible index strings bounds the expected *number* of bad
    seeds for uniform marginals, with no independence between seeds needed. -/
theorem allSeeds (s : Seeds → Signs) :
    total seeds.xs (fun v => total (tuples 248 256).xs
      (fun x => bit (expand (s v) x = none))) * 2^177 ≤ 256^248 := by
  have h := ClassicalGame.boundSum seeds.xs _ _ (fun v => shortCount (s v))
  rw [← PointMass.scale, seeds.size] at h
  apply Nat.le_of_mul_le_mul_right (c := 256^32) _ (by decide +kernel)
  rw [Nat.mul_assoc, show 2^177 * 256^32 = (2^433 : Nat) by decide +kernel, Nat.mul_comm (256^248)]
  exact h

#print axioms short
#print axioms shortCount
#print axioms allSeeds

end
end LatticePost.Sign44
