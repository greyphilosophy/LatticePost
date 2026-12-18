import SignerSplit

/-! Sequential jobs can change their payload, profile, and limit.
    The list describes the actual path taken, without a probability law.
    The cursor is a count of charged positions, separate from the lifetime
    allowance which is forfeited on fatal failure. -/
namespace LatticePost.Reference.Signer
variable {α : Type}

structure Job (α : Type) where
  valid : Bool
  ready : Bool
  cap : Nat
  tape : Nat → Event α

structure State where
  cursor : Nat
  left : Nat
  deriving DecidableEq

def issue (s : State) (q : Job α) := call q.valid q.ready q.tape s.cursor s.left q.cap

def advance (s : State) (q : Job α) : State :=
  let r := issue s q
  ⟨s.cursor+r.used,after s.left r⟩

def finish (s : State) (qs : List (Job α)) := qs.foldl advance s

def positions (s : State) : List (Job α) → List Nat
  | [] => []
  | q::qs => List.range' s.cursor (issue s q).used ++ positions (advance s q) qs

theorem issueBound (s : State) (q : Job α) :
    (issue s q).used ≤ q.cap ∧ s.cursor ≤ (advance s q).cursor ∧
      (advance s q).cursor + (advance s q).left ≤ s.cursor+s.left := by
  have b := budget q.valid q.ready q.tape s.cursor s.left q.cap
  dsimp only [advance,issue] at *
  omega

theorem lifetime (s : State) (qs : List (Job α)) :
    s.cursor ≤ (finish s qs).cursor ∧
    (finish s qs).cursor+(finish s qs).left ≤ s.cursor+s.left := by
  induction qs generalizing s with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons q qs ih =>
    specialize ih (advance s q)
    have h := issueBound s q
    rw [finish,List.foldl_cons,← finish]
    omega

theorem positionsEq (s : State) (qs : List (Job α)) :
    positions s qs = List.range' s.cursor ((finish s qs).cursor-s.cursor) := by
  induction qs generalizing s with
  | nil => simp [positions,finish]
  | cons q qs ih =>
    have h := (lifetime (advance s q) qs).1
    have idx : (advance s q).cursor = s.cursor+(issue s q).used := rfl
    rw [positions,finish,List.foldl_cons,← finish,ih]
    rw [show (finish (advance s q) qs).cursor-s.cursor =
      (issue s q).used+((finish (advance s q) qs).cursor-(advance s q).cursor) by omega,
      ← List.range'_append_1]
    rfl

theorem distinct (s : State) (qs : List (Job α)) :
    (positions s qs).Nodup ∧ (positions s qs).length ≤ s.left := by
  have h := lifetime s qs
  rw [positionsEq]
  constructor
  · exact List.nodup_range' 1 (by decide)
  · rw [List.length_range']
    omega

theorem stopped (s : State) (qs : List (Job α)) (zero : s.left = 0) :
    finish s qs = s ∧ positions s qs = [] := by
  have h := lifetime s qs
  have e : finish s qs = s := by
    cases s with | mk j n =>
      generalize finish ⟨j,n⟩ qs = r at h ⊢
      cases r
      dsimp only at *
      congr <;> omega
  simp [positionsEq,e]

theorem fatal (s : State) (q : Job α) (qs : List (Job α))
    (e : (issue s q).status = .error) :
    finish s (q::qs) = advance s q ∧ positions (advance s q) qs = [] := by
  exact stopped (advance s q) qs (by simp [advance,after,e])

def reports (s : State) : List (Job α) → List (Job α × Result α)
  | [] => []
  | q::qs => (q,issue s q)::reports (advance s q) qs

theorem everyRelease (s : State) (qs : List (Job α)) (q : Job α) (r : Result α) (x : α)
    (member : (q,r) ∈ reports s qs) (sent : r.status = .sent x) :
    ∃ j ∈ positions s qs, q.tape j = some (some x) := by
  induction qs generalizing s with
  | nil => simp [reports] at member
  | cons p ps ih =>
    rw [positions]
    simp only [reports,List.mem_cons,Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl⟩|h
    · unfold issue at sent
      obtain ⟨k,_,used,_,eq⟩ := release _ sent
      refine ⟨s.cursor+k,List.mem_append_left _ ?_,eq⟩
      rw [List.mem_range']
      exact ⟨k,by unfold issue; omega,by simp⟩
    · obtain ⟨j,mem,eq⟩ := ih _ h
      exact ⟨j,List.mem_append_right _ mem,eq⟩

#print axioms lifetime
#print axioms distinct
#print axioms fatal
#print axioms everyRelease
end LatticePost.Reference.Signer
