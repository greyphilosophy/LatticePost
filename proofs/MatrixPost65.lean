import TwoPivots

/-! The full-rank distribution of the two ML-DSA-65 products,
    for fixed short secrets, response and challenge. -/
namespace LatticePost.Completion.Mode65
open PointMass (digits tuples Tuple total bit)
open Transform ClassicalGame
open PointMass (Matrix)
open ClassicalGame (spectrum action residueSame)
open scoped Lean.Grind
open Classical
noncomputable section
set_option maxHeartbeats 900000
set_option exponentiation.threshold 80000

def row (k : Fin 1536) : Row := ⟨k.val/256,by omega⟩
def place (k : Fin 1536) (a : Column) := entry (row k) a (frequency k)

theorem places (i j : Fin 1536) (a b : Column) (eq : place i a = place j b) :
    i = j ∧ a = b := by
  have e := congrArg Fin.val eq
  dsimp only [place,row,frequency,entry] at e
  constructor <;> apply Fin.ext <;> omega

theorem allPlaces (t : Fin 7680) : ∃ i a, place i a = t := by
  refine ⟨⟨256*(t.val/1280)+t.val%256,by omega⟩,⟨t.val% 1280/256,by omega⟩,?_⟩
  apply Fin.ext
  dsimp only [place,row,frequency,entry]
  omega

def evaluations (z : Vector) : Evaluations 5 := sample (reduce z)
def rank (sk : Secrets) (z : Vector) := fullRank (evaluations (pack sk.s1)) (evaluations z)

theorem dotEq (a : Matrix) (z : Vector) (k : Fin 1536) :
    weighted (fun i => a (place k i)) (fun i => evaluations z i (frequency k)) =
      dot a (row k) (reduce z) (frequency k) := by
  rfl

def fields (x : Full) : Tuple 1536 8380417 := fun k => residue (flatten x k)
def asFull (x : Tuple 1536 8380417) : Full := fun r i => (x (output r i)).val

theorem roundFull (x : Full) (ok : ∀ r j, x r j = x r j % 8380417) :
    asFull (fields x) = x := by
  funext r j
  have r' : row (output r j) = r := by apply Fin.ext; dsimp only [row,output]; omega
  have j' : frequency (output r j) = j := by apply Fin.ext; dsimp only [frequency,output]; omega
  change ((residue (x (row (output r j)) (frequency (output r j)))).val : Int) = x r j
  rw [r',j']
  have := ok r j
  simp only [residue]
  omega

def pair (sk : Secrets) (z : Vector) (c : Challenge) (a : Matrix) : Two 1536 :=
  let t := relation a sk
  (fields t,fields (residual a t z c))

theorem unpackPair (sk : Secrets) (z : Vector) (c : Challenge) (a : Matrix) :
    asFull (pair sk z c a).1 = relation a sk ∧
    asFull (pair sk z c a).2 = residual a (relation a sk) z c := by
  constructor <;> apply roundFull <;> intro r j <;>
      simp only [relation,residual,Int.emod_emod]

theorem outputs (sk : Secrets) (z : Vector) (c : Challenge) (a b : Matrix)
    (eq : pair sk z c a = pair sk z c b) (r : Row) (j : Index) :
    dot a r (reduce (pack sk.s1)) j = dot b r (reduce (pack sk.s1)) j ∧
      dot a r (reduce z) j = dot b r (reduce z) j := by
  have ha := unpackPair sk z c a
  have hb := unpackPair sk z c b
  rw [eq,hb.1,hb.2] at ha
  have pubEq := congrArg (fun t : Full => spectrum (t r) j) ha.1
  dsimp only at pubEq
  rw [publicSpec,publicSpec] at pubEq
  have t := ha.1
  have res := ha.2
  rw [t] at res
  have same : mat a z r = mat b z r := by
    funext i
    have e := congrFun (congrFun res r) i
    dsimp only [residual] at e
    have u : 0 ≤ mat a z r i ∧ mat a z r i < 8380417 := by unfold mat; omega
    have v : 0 ≤ mat b z r i ∧ mat b z r i < 8380417 := by unfold mat; omega
    omega
  constructor
  · grind -cutsat
  · rw [← matSpec,← matSpec,same]

theorem pairUniform (sk : Secrets) (z : Vector) (c : Challenge) (ok : rank sk z)
    (test : Two 1536 → Nat) :
    (both 1536).xs.length * total (tuples 7680 8380417).xs (fun a => test (pair sk z c a)) =
    8380417^7680 * total (both 1536).xs test := by
  refine uniformImage place places allPlaces _ _ ok (pair sk z c) ?_ test
  intro a b eq k
  dsimp only
  rw [dotEq,dotEq,dotEq,dotEq]
  exact outputs sk z c a b eq _ _

def passed (sk : Secrets) (z : Vector) (c : Challenge) (a : Matrix) :=
  passes (flatten (residual a (relation a sk) z c)) (adjust (relation a sk) c)

theorem passedEq (sk : Secrets) (z : Vector) (c : Challenge) (a : Matrix) :
    accept65 c (pair sk z c a) ↔ passed sk z c a := by
  have e := unpackPair sk z c a
  have flat (v : Tuple 1536 8380417) : flatten (asFull v) = fun i => ((v i).val : Int) := by
    funext i
    have h : output (row i) (frequency i) = i := by
      apply Fin.ext; dsimp only [row,frequency,output]; omega
    exact congrArg (fun k => ((v k).val : Int)) h
  change passes (fun i => ((pair sk z c a).2 i).val) (adjust (asFull (pair sk z c a).1) c) ↔ _
  rw [← flat,e.2,e.1]
  rfl

theorem matrixPost (sk : Secrets) (z : Vector) (c : Challenge)
    (nd : (c.val.map Prod.fst).Nodup) (ok : rank sk z) :
    257 * 8380417^7680 ≤
      1000 * total (tuples 7680 8380417).xs (fun a => bit (passed sk z c a)) := by
  have law := pairUniform sk z c ok (fun p => bit (accept65 c p))
  simp only [passedEq] at law
  have h := Nat.mul_le_mul_left (8380417^7680) (independent65 c nd)
  have pos : 0 < (both 1536).xs.length := by rw [bothSize]; exact Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm _ 1000,law]
  rw [Nat.mul_left_comm _ 257,Nat.mul_left_comm _ 1000] at h
  rw [Nat.mul_left_comm _ 257,Nat.mul_comm (both 1536).xs.length]
  exact h

#print axioms pairUniform
#print axioms matrixPost
end
end LatticePost.Completion.Mode65
