import YieldNumbers

/-! Exact coordinate certificates for the completion argument.
    The wraparound cell is included. The discarded top residue occurs
    only in the public-column count, never in the residual count. -/
namespace LatticePost.Completion
open PointMass

/-- Rotate each 8,192-word block so its second index is the low part
    shifted by 4,095. The domain omits just the final residue of t. -/
def column (a : Fin 1023) (b : Fin 8192) : Fin 8380416 :=
  ⟨8192*a.val + (b.val+4097)%8192,by omega⟩

def uncolumn (x : Fin 8380416) : Fin 1023 × Fin 8192 :=
  (⟨x.val/8192,by omega⟩,⟨(x.val+4095)%8192,by omega⟩)

theorem columnRound (a : Fin 1023) (b : Fin 8192) :
    uncolumn (column a b) = (a,b) := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp only [uncolumn,column] <;> omega

theorem uncolumnRound (x : Fin 8380416) : column (uncolumn x).1 (uncolumn x).2 = x := by
  apply Fin.ext
  dsimp only [uncolumn,column]
  omega

theorem lowDigit (a : Fin 1023) (b : Fin 8192) :
    let x := ((column a b).val : Int)
    x - 8192*((x+4095)/8192) = (b.val : Int) - 4095 := by
  dsimp only [column]; omega

def cell {m l : Nat} (step mid : Int) (h : Fin m) (d : Fin l) :=
  ((h.val : Int)*step + d.val - mid) % 8380417

theorem cell44 (h : Fin 44) (d : Fin 190307) :
    let r := cell 190464 95153 h d
    Sign44.high r = h.val ∧ Sign44.lowPart r = (d.val : Int)-95153 := by
  have top : Sign44.high (cell 190464 95153 h d) = h.val := by
    simp only [Sign44.high,cell,Int.emod_emod]
    by_cases ht : (h.val : Int)*190464 + d.val - 95153 < 0
    · have hz : h.val = 0 := by omega
      rw [hz]; omega
    · have hn := Int.emod_eq_of_lt (by omega : 0 ≤ (h.val : Int)*190464 + d.val - 95153)
        (by omega : (h.val : Int)*190464 + d.val - 95153 < 8380417)
      rw [hn]
      have div : ((h.val : Int)*190464+d.val-95153+95231) / 190464 = h.val := by omega
      rw [div]; omega
  refine ⟨top,?_⟩
  simp only [Sign44.lowPart,top]
  simp only [cell,Int.emod_emod]
  by_cases ht : (h.val : Int)*190464 + d.val - 95153 < 0 <;> split <;> omega

theorem cell65 (h : Fin 16) (d : Fin 523383) :
    let r := cell 523776 261691 h d
    high r = h.val ∧ lowPart r = (d.val : Int)-261691 := by
  have top : high (cell 523776 261691 h d) = h.val := by
    simp only [high,cell,Int.emod_emod]
    by_cases ht : (h.val : Int)*523776 + d.val - 261691 < 0
    · have hz : h.val = 0 := by omega
      rw [hz]; omega
    · have hn := Int.emod_eq_of_lt (by omega : 0 ≤ (h.val : Int)*523776 + d.val - 261691)
        (by omega : (h.val : Int)*523776 + d.val - 261691 < 8380417)
      rw [hn]
      have div : ((h.val : Int)*523776+d.val-261691+261887) / 523776 = h.val := by omega
      rw [div]; omega
  refine ⟨top,?_⟩
  simp only [lowPart,top]
  simp only [cell,Int.emod_emod]
  by_cases ht : (h.val : Int)*523776 + d.val - 261691 < 0 <;> split <;> omega

theorem cellUnique {m l : Nat} {step mid : Int} {hi lo : Int → Int}
    (law : ∀ (h : Fin m) (d : Fin l),
      hi (cell step mid h d) = h.val ∧ lo (cell step mid h d) = (d.val : Int)-mid)
    {a b : Fin m} {x y : Fin l} (e : cell step mid a x = cell step mid b y) :
    a = b ∧ x = y := by
  have h := law a x
  have g := law b y
  rw [e] at h
  constructor <;> apply Fin.ext <;> omega

theorem covers44 (r : Int) (lo : -95154 < Sign44.lowPart r)
    (hi : Sign44.lowPart r < 95154) :
    ∃ h : Fin 44, ∃ d : Fin 190307, cell 190464 95153 h d = r % 8380417 := by
  have h : 0 ≤ Sign44.high r ∧ Sign44.high r < 44 := by unfold Sign44.high; omega
  refine ⟨⟨(Sign44.high r).toNat,by omega⟩,⟨(Sign44.lowPart r+95153).toNat,by omega⟩,?_⟩
  simp only [cell,Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg
    (show 0 ≤ Sign44.lowPart r + 95153 by omega)]
  simp only [Sign44.lowPart]
  split <;> omega

theorem covers65 (r : Int) (lo : -261692 < lowPart r)
    (hi : lowPart r < 261692) :
    ∃ h : Fin 16, ∃ d : Fin 523383, cell 523776 261691 h d = r % 8380417 := by
  have h : 0 ≤ high r ∧ high r < 16 := by unfold high; omega
  refine ⟨⟨(high r).toNat,by omega⟩,⟨(lowPart r+261691).toNat,by omega⟩,?_⟩
  simp only [cell,Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg
    (show 0 ≤ lowPart r + 261691 by omega)]
  simp only [lowPart]
  split <;> omega

def distance {l : Nat} (v : Int) (d : Fin l) := if v < 0 then d.val else l - 1 - d.val

/-- If the shifted digit is still in the same accepted cell, its high
    label is unchanged. This sufficient condition avoids any assumption
    of rotational symmetry at the exceptional residue. -/
theorem boundary {m l : Nat} {step mid : Int} {hi : Int → Int}
    (period : ∀ r, hi (r % 8380417) = hi r)
    (law : ∀ (h : Fin m) (d : Fin l), hi (cell step mid h d) = h.val)
    (h : Fin m) (d : Fin l) (v : Int) (change : hi (cell step mid h d + v) ≠ h.val) :
    distance v d < v.natAbs := by
  apply Classical.byContradiction
  intro bad
  unfold distance at bad
  have room : 0 ≤ (d.val : Int) + v ∧ (d.val : Int) + v < l := by split at bad <;> omega
  let k : Fin l := ⟨(d.val+v).toNat,by omega⟩
  have move : (cell step mid h d + v) % 8380417 = cell step mid h k := by
    dsimp only [cell,k]
    omega
  apply change
  rw [← period,move,law]

def changes {m l : Nat} (step mid : Int) (hi : Int → Int) (h : Fin m) (v : Int)
    (d : Fin l) := bit (hi (cell step mid h d + v) ≠ h.val)

theorem hintCount {m l : Nat} {step mid : Int} {hi : Int → Int}
    (period : ∀ r, hi (r % 8380417) = hi r)
    (law : ∀ (h : Fin m) (d : Fin l), hi (cell step mid h d) = h.val)
    (h : Fin m) (v : Int) :
    total (digits l).xs (changes step mid hi h v) ≤ v.natAbs := by
  have hit (d : Fin l) (ok : changes step mid hi h v d ≠ 0) : distance v d < v.natAbs := by
    unfold changes bit at ok
    split at ok
    · exact boundary period law h d v (by assumption)
    · contradiction
  by_cases pos : 0 < v.natAbs
  · let code (d : Fin l) : Fin v.natAbs :=
      if ok : distance v d < v.natAbs then ⟨distance v d,ok⟩ else ⟨0,pos⟩
    refine projection _ (digits l).once _ (fun x => by unfold changes bit; split <;> decide)
      (digits v.natAbs) code ?_
    intro x y hx hy eq
    have e := congrArg Fin.val eq
    simp only [code,dif_pos (hit x hx),dif_pos (hit y hy)] at e
    unfold distance at e
    apply Fin.ext
    split at e <;> omega
  · have zero : v.natAbs = 0 := by omega
    rw [zero,show 0 = (digits l).xs.length * 0 by simp,← constant]
    apply monotone
    intro d
    by_cases ok : changes step mid hi h v d ≠ 0
    · have := hit _ ok; omega
    · omega

theorem hints44 (h : Fin 44) (v : Int) :
    total (digits 190307).xs (changes 190464 95153 Sign44.high h v) ≤ v.natAbs :=
  hintCount (by intro x; simp only [Sign44.high,Int.emod_emod]) (fun a x => (cell44 a x).1) h v

theorem hints65 (h : Fin 16) (v : Int) :
    total (digits 523383).xs (changes 523776 261691 high h v) ≤ v.natAbs :=
  hintCount (by intro x; simp only [high,Int.emod_emod]) (fun a x => (cell65 a x).1) h v

#print axioms columnRound
#print axioms uncolumnRound
#print axioms lowDigit
#print axioms cellUnique
#print axioms covers44
#print axioms covers65
#print axioms hints44
#print axioms hints65
end LatticePost.Completion
