import DirectOracle
import WordExpansion

/-! The query-only strategy interface and the polynomial self-target judge.
    The same strategy, digest and tapes are used for every expansion table. -/
namespace LatticePost.Direct
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 30000

abbrev Label := Digest × Relation
abbrev J := Label → Output
abbrev Offer := Answer × Output
abbrev Plan := Bridge.Plan Input Seeds Output Offer

def label (x : Input) : Label :=
  (x.1,fun i => residue (523776 * (x.2 i).val))

theorem injective (x z : Input) (e : label x = label z) : x = z := by
  have fst := congrArg Prod.fst e
  apply Prod.ext
  · exact fst
  funext i
  have h := congrArg Fin.val (congrFun (congrArg Prod.snd e) i)
  simp only [label,residue] at h
  apply Fin.ext
  omega

theorem oracleSpace : ∃ n, 0 < n ∧ Nonempty (Space J n) := by
  have p : 0 < outputs.xs.length := by
    rw [outputs.size]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (choosePositive _ _ (by decide))
  obtain ⟨y,_⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos p)
  exact tablesExist (product (tuples 64 256) (tuples 1536 8380417)) outputs y

def expansion (g : Map49) : Expand := fun s => encodeWord (g s)

/-- The witness is checked without either seed table. -/
def Admissible (a : Matrix) (b : Relation) (o : Offer) : Prop :=
  o.1.c = encodeWord o.2 ∧ Short o.1 ∧ ∀ r i,
    (o.1.u r i + mat a o.1.z r i + action (Recovery.full b r) o.1.c.val i) % 8380417 =
      (523776 * ((o.1.input.2 (output r i)).val : Int)) % 8380417

def judge (a : Matrix) (b : Relation) (o : Offer) : Option (Input × Output) :=
  if Admissible a b o then some (o.1.input,o.2) else none

def syndrome (a : Matrix) (b : Relation) (v : Answer) : Relation :=
  fun j => residue (flatten (fun r i =>
    v.u r i + mat a v.z r i + action (Recovery.full b r) v.c.val i) j)

theorem syndromeEq (a : Matrix) (b : Relation) (v : Answer)
    (ok : ∀ r i,
      (v.u r i + mat a v.z r i + action (Recovery.full b r) v.c.val i) % 8380417 =
        (523776 * ((v.input.2 (output r i)).val : Int)) % 8380417) :
    label v.input = (v.input.1,syndrome a b v) := by
  refine Prod.ext rfl ?_
  funext j
  let r : Row := ⟨j.val/256,by omega⟩
  let i : Index := ⟨j.val%256,by omega⟩
  have e : output r i = j := by
    apply Fin.ext
    simp only [output,r,i]
    omega
  have h := ok r i
  rw [e] at h
  apply Fin.ext
  exact congrArg Int.toNat h.symm

theorem equation (a : Matrix) (b : Relation) (o : Offer) (ok : Admissible a b o) :
    label o.1.input = (o.1.input.1,syndrome a b o.1) :=
  syndromeEq a b o.1 ok.2.2

/-- The independent direct oracle is queried at the digest and the
    actual syndrome of the short vector, including its last component. -/
theorem checked (a : Matrix) (b : Relation) (j : J) (o : Offer)
    (c : Bridge.Cache Input Seeds Output) :
    Bridge.checkJ label j c (judge a b o) = 1 ↔
      Bridge.seen c o.1.input = true ∧ Admissible a b o ∧
        j (o.1.input.1,syndrome a b o.1) = o.2 := by
  by_cases h : Admissible a b o
  · simp [judge,h,Bridge.checkJ,bit,equation a b o h]
  · simp [judge,h,Bridge.checkJ]

/-- The last index is a cap on *all* expansions. A call reserves
    512 slots, a submitted signature reserves one, and the client's
    own lookups can be chosen adaptively between signing calls. -/
inductive Strategy : Nat → Nat → Nat → Type where
  | stop {q s f} : Strategy q s f
  | submit {q s f} (out : Submission) : Strategy q s (f+1)
  | query {q s f} (x : Input) (k : Seeds → Strategy q s f) : Strategy (q+1) s f
  | expand {q s f} (v : Seeds) (k : Output → Strategy q s f) : Strategy q s (f+1)
  | sign {q s f} (m : Frame) (k : Nat → Option Signature → Strategy q s f) :
      Strategy q (s+1) (f+512)

variable {q s f : Nat}

def erase (g : Map49) {q s f : Nat} (p : Strategy q s f) : Search :=
  match p with
  | .stop => .stop
  | .submit out => .submit out
  | .query x k => .query x fun v => erase g (k v)
  | .expand v k => erase g (k (g v))
  | .sign m k => .sign m fun i o => erase g (k i o)

theorem within (g : Map49) (p : Strategy q s f) : Budget (erase g p) q s := by
  induction p with
  | stop => exact True.intro
  | submit => exact True.intro
  | query x k ih => rw [erase,Budget]; exact ⟨Nat.zero_lt_succ _,ih⟩
  | expand v k ih => exact ih _
  | sign m k ih => rw [erase,Budget]; exact ⟨Nat.zero_lt_succ _,ih⟩

structure Restricted (q s f : Nat) where
  digest : Matrix → Relation → DigestFn
  strategy : Matrix → Relation → Strategy q s f

def game (r : Restricted q s f) (g : Map49) : Game q s :=
  ⟨expansion g,r.digest,fun a t => erase g (r.strategy a t),fun a t => within g (r.strategy a t)⟩

#print axioms injective
#print axioms oracleSpace
#print axioms syndromeEq
#print axioms equation
#print axioms checked
#print axioms within

end
end LatticePost.Direct
