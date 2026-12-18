import SequenceCount

/-! Link both statistics to the report list on a single handle.
    Reserve the sum of the public caps, without requiring every draw
    to be spent. A fatal outcome disables the rest of the list. -/
namespace LatticePost.Reference.Signer.Sequence
open PointMass
variable {X α : Type}

def job (t : Nat → X) (q : Request X α) : Job α :=
  ⟨true,true,q.cap,q.rule ∘ t⟩

def tally : List (Job α × Result α) → Nat
  | [] => 0
  | (_,r)::rs => released r.status + tally rs

def complete : List (Job α × Result α) → Nat
  | [] => 1
  | (_,r)::rs => released r.status * complete rs

theorem disabled (qs : List (Request X α)) (t : Nat → X) (s : State)
    (zero : s.left = 0) : tally (reports s (qs.map (job t))) = 0 := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    have h : issue s (job t q) = ⟨0,.exhausted⟩ := by
      simp only [issue,job,readyEq,zero,Nat.min_zero,run]
    rw [List.map_cons,reports,tally,h,ih _ (by simp [advance,h,after,zero])]
    rfl

theorem statistics (qs : List (Request X α)) (t : Nat → X) (s : State)
    (reserve : limit qs ≤ s.left) :
    tally (reports s (qs.map (job t))) = sent qs (drop t s.cursor) ∧
    complete (reports s (qs.map (job t))) = allSent qs (drop t s.cursor) := by
  induction qs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    rw [limit] at reserve
    let r := issue s (job t q)
    have eq : run (q.rule ∘ drop t s.cursor) 0 q.cap = r := by
      unfold r
      rw [issue,job,readyEq,Nat.min_eq_left (by omega : q.cap ≤ s.left)]
      exact (shift (q.rule ∘ t) s.cursor q.cap).symm
    have used : r.used ≤ q.cap := (issueBound s (job t q)).1
    let next := advance s (job t q)
    have resume : drop (drop t s.cursor) r.used = drop t next.cursor := by
      funext i
      simp only [drop,advance,next,r,Nat.add_assoc]
    simp only [List.map_cons,reports,tally,complete,sent,allSent,combine,eq,resume,Nat.mul_one]
    change released r.status + tally (reports next _) = _ ∧
      released r.status * complete (reports next _) = _
    by_cases h : r.status = .error
    · have z : next.left = 0 := by change after s.left r = 0; simp [after,h]
      rw [disabled _ _ _ z,h]
      simp [live,released]
    · have left : limit qs ≤ next.left := by
        change limit qs ≤ after s.left r
        unfold after
        split <;> first | contradiction | omega
      have tail := ih next left
      rw [tail.1,tail.2]
      cases hv : r.status <;> first | contradiction | simp [live]

theorem totals (xs : List X) (pad : X) (qs : List (Request X α)) (left : Nat)
    (reserve : limit qs ≤ left) :
    let rs := fun t => reports ⟨0,left⟩ (qs.map (job t))
    total (tapes xs pad (limit qs)) (fun t => tally (rs t)) = count xs pad qs ∧
    total (tapes xs pad (limit qs)) (fun t => complete (rs t)) =
      qs.foldr (fun q rest => score xs pad released q.rule q.cap * rest) 1 := by
  have eq (t : Nat → X) : drop t 0 = t := by funext i; simp [drop]
  have h (t : Nat → X) := statistics qs t ⟨0,left⟩ reserve
  simp only [fun t => (h t).1,fun t => (h t).2,eq]
  exact ⟨exactCount _ _ _,allCount _ _ _⟩

#print axioms statistics
#print axioms totals
end LatticePost.Reference.Signer.Sequence
