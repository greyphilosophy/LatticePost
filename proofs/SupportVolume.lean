import SparseChoices

/-! An upper bound on honest acceptance. The chosen signed positions
    may depend on the mask, even for a fixed key and hash source. -/
namespace LatticePost.Reference.Support
open PointMass (Space Tuple total product projection tuples)
open ClassicalGame (Term)
open Fork.Ideal (Word words)
open Classical
noncomputable section

abbrev Pattern (k : Nat) := {xs : Word // xs ∈ words 256 k}
def choices (k : Nat) := 2^k * Fork.Ideal.choose 256 k

def patterns (k : Nat) : Space (Pattern k) (choices k) where
  xs := (words 256 k).attach
  size := by rw [List.length_attach,Fork.Ideal.count]; rfl
  all := List.mem_attach _
  once := by
    have nd : ((words 256 k).attach.map (fun w => w.val)).Nodup := by
      rw [show (fun w : Pattern k => w.val) = (fun w => id w.val) from rfl,
        List.attach_map_val,List.map_id]
      exact Fork.Ideal.once _ _
    exact (List.pairwise_map.mp nd).imp (fun ne e => ne (congrArg Subtype.val e))

theorem volume {n b w k : Nat} (positive : 0 < w) (lo : Vec n)
    (hits : Tuple n b → Nat) (c : Tuple n b → List Term) (z : Tuple n b → Vec n)
    (binary : ∀ x, hits x ≤ 1)
    (valid : ∀ x, hits x ≠ 0 →
      (c x).length = k ∧ ((c x).map Prod.fst).Nodup ∧ inBox w lo (z x))
    (unique : ∀ x y, (c x).Perm (c y) → z x = z y → x = y) :
    total (tuples n b).xs hits ≤ choices k * w^n := by
  by_cases one : ∃ x, hits x ≠ 0
  · obtain ⟨x₀,h₀⟩ := one
    have pat (x) (h : hits x ≠ 0) : encode (c x) ∈ words 256 k := by
      obtain ⟨size,nd,_⟩ := valid x h
      exact (Fork.Ideal.member _ _ _).mpr
        ⟨by simp [encode,Space.size],(weightEq _ nd).trans size⟩
    let support (x) : Pattern k :=
      if h : hits x ≠ 0 then ⟨_,pat x h⟩ else ⟨_,pat x₀ h₀⟩
    let coord (x) (i : Fin n) : Fin w :=
      ⟨(z x i - lo i).toNat % w,Nat.mod_lt _ positive⟩
    have value (x) (h : hits x ≠ 0) (i : Fin n) :
        z x i = lo i + (coord x i).val := by
      have e := (valid x h).2.2 i
      simp only [coord]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    apply projection _ (tuples n b).once hits binary (product (patterns k) (tuples n w))
      (fun x => (support x,coord x))
    intro x y hx hy he
    obtain ⟨s,e⟩ := Prod.mk.inj he
    apply unique
    · apply sameSupport _ _ (valid x hx).2.1 (valid y hy).2.1
      simpa only [support,dif_pos hx,dif_pos hy] using congrArg Subtype.val s
    · funext i
      rw [value x hx,value y hy,e]
  · have h : hits = fun _ => 0 := funext (fun x => by
      apply byContradiction
      intro ne
      exact one ⟨x,ne⟩)
    simp [h,PointMass.constant]

#print axioms volume
end
end LatticePost.Reference.Support
