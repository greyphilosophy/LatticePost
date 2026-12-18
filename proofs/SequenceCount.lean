import SequenceStep

/-! Counts of all releases over an ordered list of valid prepared
    requests. Fatal stops suppress every subsequent release. -/
namespace LatticePost.Reference.Signer.Sequence
open PointMass
variable {X α : Type}

structure Request (X α : Type) where
  cap : Nat
  rule : X → Event α

def limit : List (Request X α) → Nat
  | [] => 0
  | q::qs => q.cap + limit qs

def live : Status α → Nat
  | .error => 0
  | _ => 1

def sent : List (Request X α) → (Nat → X) → Nat
  | [],_ => 0
  | q::qs,t => combine released q.rule q.cap (fun _ => 1) t +
      combine live q.rule q.cap (sent qs) t

def count (xs : List X) (pad : X) : List (Request X α) → Nat
  | [] => 0
  | q::qs => score xs pad released q.rule q.cap * xs.length^(limit qs) +
    score xs pad live q.rule q.cap * count xs pad qs

theorem sentStable (xs : List X) (pad : X) (qs : List (Request X α)) :
    stable xs pad (sent qs) (limit qs) (count xs pad qs) := by
  induction qs with
  | nil =>
    intro extra
    change total _ (fun _ => 0) = _ * 0
    rw [constant,Nat.mul_zero,Nat.mul_zero]
  | cons q qs ih =>
    have all : stable xs pad (fun _ => 1) (limit qs) (xs.length^(limit qs)) := by
      intro extra
      rw [constant,tapeSize,Nat.pow_add,Nat.mul_one,Nat.mul_comm]
    intro extra
    have h := extend xs pad released q.rule _ _ _ q.cap all extra
    have cont := extend xs pad live q.rule _ _ _ q.cap ih extra
    rw [limit,count,Nat.mul_add,← h,← cont,← plus]
    rfl

theorem exactCount (xs : List X) (pad : X) (qs : List (Request X α)) :
    total (tapes xs pad (limit qs)) (sent qs) = count xs pad qs := by
  simpa using sentStable xs pad qs 0

def allSent : List (Request X α) → (Nat → X) → Nat
  | [],_ => 1
  | q::qs,t => combine released q.rule q.cap (allSent qs) t

theorem allStable (xs : List X) (pad : X) (qs : List (Request X α)) :
    stable xs pad (allSent qs) (limit qs)
      (qs.foldr (fun q rest => score xs pad released q.rule q.cap * rest) 1) := by
  induction qs with
  | nil =>
    intro extra
    change total _ (fun _ => 1) = _ * 1
    rw [constant,tapeSize,limit,Nat.zero_add]
  | cons q qs ih =>
    rw [List.foldr_cons,limit]
    exact extend xs pad released q.rule _ _ _ q.cap ih

theorem allCount (xs : List X) (pad : X) (qs : List (Request X α)) :
    total (tapes xs pad (limit qs)) (allSent qs) =
      qs.foldr (fun q rest => score xs pad released q.rule q.cap * rest) 1 := by
  simpa using allStable xs pad qs 0

theorem survive (xs : List X) (pad : X) (q : Request X α) :
    score xs pad live q.rule q.cap + score xs pad failed q.rule q.cap =
      xs.length^q.cap := by
  rw [score,score,← plus]
  have h (s : Status α) : live s + failed s = 1 := by cases s <;> rfl
  simp only [paid,h,constant,tapeSize,Nat.mul_one]

#print axioms exactCount
#print axioms allCount
#print axioms survive
end LatticePost.Reference.Signer.Sequence
