import MixedJobs

/-! Cumulative caps and lifetime allocation in tests/held_recovery.c.
    These results are about the specified schedule, not observed rows. -/
namespace LatticePost.Reference.Signer.Sequence
variable {α X : Type}

def buckets := [1,32,512,4096,131072]

def increments : Nat → List Nat → List Nat
  | _,[] => []
  | prior,x::xs => (x-prior) :: increments x xs

def chunked (t : Nat → Event α) (j : Nat) (chunks : List Nat) :=
  chunks.foldl (fun r k => resume t j k r) (run t j 0)

theorem cumulative (t : Nat → Event α) (j n : Nat) (chunks : List Nat) :
    chunks.foldl (fun r k => resume t j k r) (run t j n) = run t j (n+chunks.sum) := by
  induction chunks generalizing n with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons,← splitRun,ih,List.sum_cons,Nat.add_assoc]

theorem bucketed (t : Nat → Event α) (j : Nat) :
    chunked t j (increments 0 buckets) = run t j 131072 := by
  rw [chunked,cumulative]
  rfl

theorem probes (t : Nat → Event α) (s : State) :
    let bad : Job α := ⟨false,true,1,t⟩
    let zero : Job α := ⟨true,true,0,t⟩
    issue s bad = ⟨0,.invalid⟩ ∧ issue s zero = ⟨0,.exhausted⟩ ∧
      advance (advance s bad) zero = s := by
  cases s
  simp [issue,advance,call,after]

def held (caps : List Nat) := caps = List.replicate 64 131072

def futureCost : List Nat → Nat
  | [] => 0
  | k::ks => k*ks.length + futureCost ks

theorem costs (qs : List (Request X α)) :
    limit qs = (qs.map Request.cap).sum ∧ exposure qs = futureCost (qs.map Request.cap) := by
  induction qs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih => simp only [limit,exposure,ih.1,ih.2,List.map_cons,List.sum_cons,
      futureCost,List.length_map,and_self]

theorem schedule (qs : List (Request X α)) (h : held (qs.map Request.cap)) :
    limit qs = 8388608 ∧ exposure qs = 264241152 := by
  unfold held at h
  rw [(costs qs).1,(costs qs).2,h]
  decide +kernel

private theorem cancel (a b n : Nat) (h : a * 2^28 ≤ b * 2^28 + 264241152*n) :
    a ≤ b + n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^28 by decide)
  rw [Nat.add_mul,Nat.mul_comm n]
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)

theorem heldLoss (xs : List X) (pad : X) (qs : List (Request X α)) (bits : Nat)
    (h : held (qs.map Request.cap))
    (ok : nominal xs pad qs * 2^(bits+28) ≤ count xs pad qs * 2^(bits+28) +
       exposure qs * xs.length^(limit qs)) :
    nominal xs pad qs * 2^bits ≤ count xs pad qs * 2^bits + xs.length^(limit qs) := by
  obtain ⟨_,E⟩ := schedule qs h
  rw [E,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc (count _ _ _)] at ok
  exact cancel _ _ _ ok

#print axioms bucketed
#print axioms probes
#print axioms schedule
#print axioms heldLoss
end LatticePost.Reference.Signer.Sequence
