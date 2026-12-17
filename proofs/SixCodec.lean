import LatticePost

/-!
Canonical base-six words in little-endian order, modeled as lists of
natural digits. This proves the integer conversion independently of Node.
-/
namespace LatticePost.SixCodec

def digits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => x % 6 :: digits n (x / 6)

def value : List Nat → Nat
  | [] => 0
  | a :: rest => a + 6 * value rest

theorem validDigits (n x : Nat) :
    (digits n x).length = n ∧ ∀ a ∈ digits n x, a < 6 := by
  induction n generalizing x with
  | zero => simp [digits]
  | succ n ih =>
    have h := ih (x/6)
    simp only [digits, List.length_cons, h.1, List.mem_cons]
    exact ⟨True.intro, fun a ha => ha.elim (fun e => e ▸ Nat.mod_lt x (by decide)) (h.2 a)⟩

theorem unpack (n x : Nat) (fits : x < 6^n) :
    value (digits n x) = x := by
  induction n generalizing x with
  | zero => simp [digits, value]; simp at fits; omega
  | succ n ih =>
    rw [Nat.pow_succ] at fits
    rw [digits, value, ih (x/6) (by omega)]
    omega

theorem repack (xs : List Nat) (valid : ∀ a ∈ xs, a < 6) :
    digits xs.length (value xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have ha := valid a (by simp)
    have h := ih (fun b hb => valid b (List.mem_cons_of_mem _ hb))
    rw [List.length_cons, value, digits,
      show (a + 6 * value rest) % 6 = a by omega,
      show (a + 6 * value rest) / 6 = value rest by omega, h]

def readPayload (xs : List Nat) : Option Nat :=
  if value xs < 256^413 then some (value xs) else none

theorem recover (x : Nat) (fits : x < 256^413) :
    readPayload (digits 1280 x) = some x := by
  rw [readPayload, unpack _ _ (Nat.lt_trans fits sixCapacity.1), if_pos fits]

theorem canonical (xs : List Nat) (size : xs.length = 1280)
    (valid : ∀ a ∈ xs, a < 6) (x : Nat) (ok : readPayload xs = some x) :
    x < 256^413 ∧ xs = digits 1280 x := by
  unfold readPayload at ok
  split at ok
  · rename_i fits
    cases ok
    exact ⟨fits, by rw [← size, repack xs valid]⟩
  · contradiction

#print axioms validDigits
#print axioms recover
#print axioms canonical
end LatticePost.SixCodec
