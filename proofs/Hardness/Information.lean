import Hardness.Count

/-! Conditional information price for proof generation.
    We state universal lower bounds without presupposing that H has a proof.
    The verifier is a predicate, with its running time outside generation cost.
    Consequently no polynomial bound on kernel checking is used. -/
namespace ProofInfo
open LatticePost.Fixed
set_option exponentiation.threshold 500

def lg (t : Nat) := if t ≤ 1 then 0 else (t-1).log2 + 1
def price (bits time : Nat) := bits + lg time

theorem lg_le {t k : Nat} : lg t ≤ k ↔ t ≤ 2^k := by
  unfold lg
  split
  · have := Nat.two_pow_pos k
    omega
  · have nz : t-1 ≠ 0 := by omega
    rw [Nat.add_one_le_iff,Nat.log2_lt nz]
    omega

theorem feasible {l t b : Nat} :
    price l t ≤ b ↔ l ≤ b ∧ t ≤ 2^(b-l) := by
  rw [← lg_le]
  unfold price
  omega

abbrev Word := List UInt8
abbrev Test := Word → Word → Prop
-- Runs input program output time. The bit list accounts for the generator.
abbrev Runs := Word → List Bool → Word → Nat → Prop

def Lower (U : Runs) (V : Test) (x : Word) (b : Nat) : Prop :=
  ∀ p w t, U x p w t → V x w → b ≤ price p.length t

theorem search_cut {U : Runs} {V : Test} {x : Word} {b : Nat} :
    Lower U V x (b+1) ↔
    ∀ p : List Bool, p.length ≤ b →
    ∀ w t, t ≤ 2^(b-p.length) → U x p w t → ¬V x w := by
  constructor
  · intro h p hp w t ht run valid
    exact Nat.not_lt.mpr (feasible.mpr ⟨hp,ht⟩) (h p w t run valid)
  · intro h p w t run valid
    by_cases z : price p.length t ≤ b
    · obtain ⟨a,c⟩ := feasible.mp z
      exact (h p a w t c run valid).elim
    · omega

-- Every code of l bits gets the same time allowance. Each layer therefore
-- has the same total simulated-time allowance, before proof checking.
theorem layer (b l : Nat) (h : l ≤ b) : 2^l * 2^(b-l) = (2:Nat)^b := by
  rw [← Nat.pow_add,Nat.add_sub_of_le h]

theorem tradeoff {U : Runs} {V : Test} {x : Word} {b : Nat}
    (lb : Lower U V x (b+1)) {p w t} (r : U x p w t) (v : V x w)
    (h : p.length ≤ b) : 2^(b-p.length) < t :=
  Nat.lt_of_not_ge fun z => search_cut.mp lb p h w t z r v

-- Any transfer across encodings or machines must account for its overhead.
theorem transport {U W : Runs} {V D : Test} {x y : Word} {b c : Nat}
    (sim : ∀ p w t, W y p w t → D y w →
      ∃ q a s, U x q a s ∧ V x a ∧ price q.length s ≤ price p.length t + c)
    (lb : Lower U V x b) : Lower W D y (b-c) := by
  intro p w t r d
  obtain ⟨q,a,s,u,v,h⟩ := sim p w t r d
  have := lb q a s u v
  omega

-- A one-bit shortcut on another machine, with the full serial writing cost.
def specialized (U : Runs) (a : Word) : Runs :=
  fun x p w t => (p = [false] ∧ w = a ∧ t = max 1 (8*a.length)) ∨
    ∃ q, p = true :: q ∧ U x q w t

theorem oneBit {V : Test} {x a : Word} (U : Runs) (valid : V x a) :
    ¬ Lower (specialized U a) V x (2 + lg (max 1 (8*a.length))) := by
  intro h
  have z := h [false] a _ (Or.inl ⟨rfl,rfl,rfl⟩) valid
  simp only [price,List.length_cons,List.length_nil] at z
  omega

-- A separate large bound for a certificate format that explicitly pays at
-- least one emitted bit per listed reservation. No machine assumption other
-- than a serial output limit is needed.
theorem explicit_list (p : Program) (legal : syntaxOK p) (small : LatticePost.Paid.size p ≤ 2^126)
    (xs : List Explicit.Cell) (covers : ∀ w r t, fits p w r t → (w,r,t) ∈ xs)
    (bits time : Nat) (serial : xs.length ≤ time) : bits + 330 ≤ price bits time := by
  have z := Nat.le_trans (Explicit.listLower p legal small xs covers) serial
  have h : 330 ≤ lg time := by
    by_cases q : lg time ≤ 329
    · have := lg_le.mp q
      omega
    · omega
  exact Nat.add_le_add_left h bits

theorem serial_bound {U : Runs} {V : Test} {x : Word}
    (rate : ∀ p w t, U x p w t → 8*w.length ≤ t)
    (noShort : ∀ w, w.length ≤ 4 → ¬V x w) :
    Lower U V x 6 := by
  intro p w t r hw
  have hr := rate p w t r
  have n : ¬w.length ≤ 4 := fun h => noShort w h hw
  have l : 6 ≤ lg t := by
    by_cases k : lg t ≤ 5
    · have := lg_le.mp k
      omega
    · omega
  unfold price
  omega

-- The computed branch is abstracted by actual executions of n instructions
-- of source code. Compressed n-op programs cost 1+3*n description bits.
abbrev Tape := Word → Nat → Word → Nat → Prop
def Form (U : Runs) (T : Tape) :=
  ∀ x p w t, U x p w t → 8*w.length ≤ t ∧
    (1+8*w.length = p.length ∨
     ∃ n, p.length = 1+3*n ∧ T x n w t)

theorem audited {U : Runs} {V : Test} {T : Tape} {x : Word}
    (format : Form U T)
    (noShort : ∀ w, w.length ≤ 4 → ¬V x w)
    (checked : ∀ n, n ≤ 12 → ∀ w t, 5 ≤ w.length →
      t ≤ 2^(45-(1+3*n)) → T x n w t → ¬V x w) :
    Lower U V x 46 := by
  apply (search_cut (b := 45)).mpr
  intro p hp w t ht r v
  have hw : 5 ≤ w.length := Nat.lt_of_not_ge (fun h => noShort w h v)
  obtain ⟨speed,mode⟩ := format x p w t r
  have big : 6 ≤ lg t := by
    by_cases s : lg t ≤ 5
    · have := lg_le.mp s
      omega
    · omega
  have e := lg_le.mpr ht
  rcases mode with lit | ⟨n,hn,rt⟩
  · omega
  · rw [hn] at ht
    exact checked n (by omega) w t hw ht rt v

#print axioms search_cut
#print axioms layer
#print axioms tradeoff
#print axioms transport
#print axioms oneBit
#print axioms explicit_list
#print axioms serial_bound
#print axioms audited
end ProofInfo
