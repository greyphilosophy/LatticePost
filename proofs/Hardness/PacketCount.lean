import WirePacket

/-!
Two facts about the pinned packet grammar. For any profile, every payload
has a parser preimage. At 160 and 1440 bytes the payload sets have the stated
cardinalities. No authentication claim is made.
-/
namespace LatticePost.ProofCost
open PointMass Classical ClassicalGame Transform Bounds Forgery Stream Wire
open ClassicalStep QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 50000
set_option maxHeartbeats 2000000

def number (k : ProfileId) := 256 ^ capacity k

def payloadAt (k : ProfileId) (i : Fin (number k)) : Payload :=
  ⟨k, emit 256 (by decide) (capacity k) i.val⟩

theorem payloadIndex (k : ProfileId) (i : Fin (number k)) :
    value (payloadAt k i).data = i.val := readEmit (by decide) _ i.isLt

theorem distinct (k : ProfileId) (i j : Fin (number k))
    (h : payloadAt k i = payloadAt k j) : i = j := by
  apply Fin.ext
  rw [← payloadIndex k i, ← payloadIndex k j,h]

theorem covers (p : Payload) : ∃ i : Fin (number p.idx), payloadAt p.idx i = p := by
  cases p with
  | mk k d =>
    refine ⟨⟨value d,valueBound d⟩, ?_⟩
    simp only [payloadAt,emitRead]

theorem profiles : number 0 = 2^1280 ∧ number 32 = 2^11520 := by decide +kernel

theorem hasEncoding (p : Payload) :
    ∃ xs : List Byte, xs.length = 3309 ∧
      ∃ s : Signature, submission (code p.idx) xs = some (p,s) := by
  let z := lo (asFrame p)
  have box : inside (asFrame p) z := by
    intro j
    have hw := (Wide.sizes (asFrame p).idx).1
    unfold z
    omega
  let s : Signature := (fun _ => 0, z, fun _ => false)
  have ht (xs : List (Fin 1536)) : xs.countP (fun _ => false) = 0 := by
    exact List.countP_eq_zero.mpr (by intros; decide)
  have ok : allowed s := by
    refine ⟨boxBound _ _ box,?_⟩
    change (digits 1536).xs.countP (fun _ => false) ≤ 55
    rw [ht]; decide
  exact ⟨packSig s,sigSize s ok,s,(submissionIff _ _ _ _).mpr ⟨rfl,ok,rfl,box⟩⟩

-- Multiplying the union bound 30/2^582 + 11/2^280 by 2^582.
theorem setupArithmetic : (30 + 11 * 2^(582-280))*2^276 < 2^582 := by decide +kernel

-- One zero-initialized output on the specified board, including tag and mode.
theorem fixedOutputCost : 2 * (8*(3309+1) + 2 + 1) = 52966 ∧ 52966 < 2^128 := by
  decide +kernel

#print axioms profiles
#print axioms payloadIndex
#print axioms distinct
#print axioms covers
#print axioms hasEncoding
#print axioms Stream.matrixTail
#print axioms Stream.shortTail
#print axioms setupArithmetic
#print axioms fixedOutputCost
end
end LatticePost.ProofCost
