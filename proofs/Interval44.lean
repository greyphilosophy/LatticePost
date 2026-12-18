import ByteTranscript44
import LowerResults44
import GuardResults44

/-! One population and one byte-level release count for both endpoints.
    The expansion indices, setup and commitment table are each sampled
    once per job and retained on every retry. -/
namespace LatticePost.Completion.Mode44
open PointMass (product tuples Space total)
open Guard (slot)
open Sign44 (tables Digest)
noncomputable section
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 90000

variable {n : Nat} (es : Space IndexTable n) (aux : SignsTable)
  (m : Job) (mu : Key → Digest)

def byteWins (t : Nat) :=
  total es.xs (fun e => total (product keySet matrices).xs
    (fun k => byteCount m mu k (indicesSource aux e) t))

def bytePopulation (t : Nat) :=
  es.xs.length * ((product keySet matrices).xs.length *
    (tables.xs.length * (tuples 4276 256).xs.length^t))

theorem sameWins (t : Nat) : byteWins es aux m mu t = finiteWins es aux m mu t := by
  unfold byteWins finiteWins
  apply congrArg (total es.xs)
  funext e
  unfold wordCount
  apply congrArg (total (product keySet matrices).xs)
  funext k
  unfold byteCount
  apply congrArg (total tables.xs)
  funext h
  unfold bytes
  rw [indicesLaw,transcriptLaw]
  exact byteScore (n := 1069) (Sign44.run k.2 (secret k.1) (Sign44.boundedExpansion aux e)
    (message m mu k) h) t

theorem samePopulation (t : Nat) : bytePopulation es t = finitePopulation es t := by
  have eq : (tuples 4276 256).xs.length = Sign44.maskTapes.xs.length := wordSize 1069
  rw [bytePopulation,finitePopulation,eq]
  exact (show ∀ a b c d : Nat, a*(b*(c*d)) = (a*d)*(b*c) from by
    intro a b c d; ac_rfl) _ _ _ _

theorem positivePopulation (t : Nat) : 0 < bytePopulation es t := by
  have ep := List.length_pos_of_mem (es.all (fun _ _ => 0))
  have kp : 0 < (product keySet matrices).xs.length := by
    rw [Space.size]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have tp : 0 < tables.xs.length := by rw [tables.size]; exact Sign44.tablePositive
  have bp : 0 < (tuples 4276 256).xs.length := by rw [Space.size]; exact Nat.pow_pos (by decide)
  exact Nat.mul_pos ep (Nat.mul_pos kp (Nat.mul_pos tp (Nat.pow_pos bp)))

theorem interval (j : Fin 3) :
    let value := byteWins es aux m mu (2^slot j)
    let size := bytePopulation es (2^slot j)
    0 < size ∧ 0 < value ∧
    Lower.certified value size (Lower.select (lowerLine m.idx) j).finite ∧
    Guard.certified value size (Guard.select (line m.idx) j) := by
  have low := finiteFloor es aux m mu j
  rw [← sameWins,← samePopulation] at low
  have pos := positivePopulation es (2^slot j)
  have sent := Nat.lt_of_lt_of_le (Nat.mul_pos pos low.1) low.2
  refine ⟨pos,Nat.pos_of_mul_pos_left sent,low,?_⟩
  exact pool es.xs (product keySet matrices).xs
      (fun e k => byteCount m mu k (indicesSource aux e) (2^slot j))
      _ _ (fun e k => reported m mu k (indicesSource aux e) j)

#print axioms sameWins
#print axioms samePopulation
#print axioms positivePopulation
#print axioms interval
end
end LatticePost.Completion.Mode44
