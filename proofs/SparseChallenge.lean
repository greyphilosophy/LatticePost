import Challenge44

/-! Correctness of the ordered writes in SampleInBall, including i = j.
    Positions stay distinct even when accepted candidate bytes repeat. -/
namespace LatticePost.Reference.Ball
open Transform
open ClassicalGame (Term)
open Stream (Byte)

def value (b : Bool) : F := if b then -1 else 1

def coeff : List Term → Poly
  | [], _ => 0
  | e::xs, k => if e.1 = k then value e.2 else coeff xs k

def safe (n : Nat) (xs : List Term) :=
  (xs.map Prod.fst).Nodup ∧ ∀ e ∈ xs, e.1.val < n + xs.length

def move (i j : Index) (e : Term) : Term := if e.1 = j then (i,e.2) else e
def push (i j : Index) (b : Bool) (xs : List Term) :=
  (j,b) :: xs.map (move i j)

theorem fresh {n : Nat} {xs : List Term} (ok : safe n xs)
    {i j : Index} (next : i.val = n + xs.length) (order : j.val ≤ i.val)
    (b : Bool) : safe n (push i j b xs) := by
  obtain ⟨nd,below⟩ := ok
  constructor
  · rw [push,List.map_cons,List.nodup_cons]
    constructor
    · simp only [List.mem_map]
      rintro ⟨y,⟨x,mem,rfl⟩,same⟩
      have h := below x mem
      unfold move at same
      have ne : x.1 ≠ i := fun e => by have := congrArg Fin.val e; omega
      split at same <;> grind
    · rw [List.map_map]
      unfold List.Nodup
      rw [List.pairwise_map]
      unfold List.Nodup at nd
      rw [List.pairwise_map] at nd
      refine nd.imp_of_mem ?_
      intro e f he hf diff
      have lt := below e he
      have le := below f hf
      simp only [Function.comp_apply,move]
      have nei : e.1 ≠ i := fun g => by have := congrArg Fin.val g; omega
      have nfi : f.1 ≠ i := fun g => by have := congrArg Fin.val g; omega
      split <;> split <;> grind
  · simp only [push,List.length_cons,List.length_map,List.mem_cons,List.mem_map]
    rintro e (rfl|⟨x,mem,rfl⟩)
    · simp only; omega
    · have h := below x mem
      unfold move
      split
      · simp only; omega
      · omega

/-- The two selected stores are equivalent to copying c[j] to c[i]
    and then placing the new sign at c[j]. -/
def twoWrites (i j : Index) (b : Bool) (p : Poly) : Poly :=
  fun k => if j = k then value b else if i = k then p j else p k

private theorem moved (xs : List Term) (i j k : Index) (diff : j ≠ k)
    (old : ∀ e ∈ xs, e.1 ≠ i) :
    coeff (xs.map (move i j)) k = if i = k then coeff xs j else coeff xs k := by
  induction xs with
  | nil => simp [coeff]
  | cons e xs ih =>
    have ne := old e (by simp)
    rw [List.map_cons,coeff,ih (fun a ha => old a (by simp [ha])),coeff,coeff]
    unfold move
    by_cases eq : e.1 = j
    · by_cases h : i = k <;> simp [eq,diff,h]
    · simp [eq]
      split <;> grind

theorem copy {n : Nat} {xs : List Term} (ok : safe n xs)
    {i : Index} (next : i.val = n + xs.length) (j : Index) (b : Bool) :
    coeff (push i j b xs) = twoWrites i j b (coeff xs) := by
  funext k
  rw [push,coeff,twoWrites]
  by_cases h : j = k
  · simp [h]
  · simp only [if_neg h]
    exact moved xs i j k h (fun e he g => by have := ok.2 e he; have eq := congrArg Fin.val g; omega)

def insert (tau n : Nat) (sign : Nat → Bool) (xs : List Term) (j : Byte) :=
  if xs.length < tau ∧ j.val ≤ n + xs.length then
    push (Fin.ofNat 256 (n + xs.length)) j (sign xs.length) xs
  else xs

abbrev State := Nat × Poly
def step (tau n : Nat) (sign : Nat → Bool) (s : State) (j : Byte) : State :=
  if s.1 < tau ∧ j.val ≤ n + s.1 then
    (s.1+1,twoWrites (Fin.ofNat 256 (n+s.1)) j (sign s.1) s.2)
  else s

def view (xs : List Term) : State := (xs.length,coeff xs)

theorem trace {tau n : Nat} (room : n+tau = 256) (sign : Nat → Bool)
    (js : List Byte) (xs : List Term) (ok : safe n xs) :
    safe n (js.foldl (insert tau n sign) xs) ∧
    view (js.foldl (insert tau n sign) xs) = js.foldl (step tau n sign) (view xs) := by
  induction js generalizing xs with
  | nil => exact ⟨ok,rfl⟩
  | cons j js ih =>
    rw [List.foldl_cons,List.foldl_cons]
    have once : safe n (insert tau n sign xs j) ∧
        view (insert tau n sign xs j) = step tau n sign (view xs) j := by
      unfold insert step view
      dsimp only
      split
      · rename_i h
        have idx : (Fin.ofNat 256 (n+xs.length)).val = n+xs.length :=
          Nat.mod_eq_of_lt (by omega)
        refine ⟨fresh ok idx (by omega) _,Prod.ext ?_ (copy ok idx _ _)⟩
        simp [push]
      · exact ⟨ok,rfl⟩
    rw [← once.2]
    exact ih _ once.1

theorem insert44 (s : Sign44.Signs) :
    Sign44.insertAt s = insert 39 217 (Sign44.sign s) := by
  funext xs j
  unfold Sign44.insertAt insert
  split
  · rename_i h
    have same : (⟨217+xs.length,by omega⟩ : Index) = Fin.ofNat 256 (217+xs.length) :=
      Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    simp only [push,same]; rfl
  · rfl

theorem insert65 (s : Stream.Tape) :
    Stream.insertAt s = insert 49 207 (Stream.sign s) := by
  funext xs j
  unfold Stream.insertAt insert
  split
  · rename_i h
    have same : (⟨207+xs.length,by omega⟩ : Index) = Fin.ofNat 256 (207+xs.length) :=
      Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    simp only [push,same]; rfl
  · rfl

theorem challenge44 (s : Sign44.Signs) (x : Sign44.Chunk) (c : Sign44.Challenge)
    (ok : Sign44.expand s x = some c) :
    (c.val.map Prod.fst).Nodup ∧ (39,coeff c.val) =
      (List.ofFn x).foldl (step 39 217 (Sign44.sign s)) (view []) := by
  have h := trace (tau := 39) (n := 217) rfl (Sign44.sign s) (List.ofFn x) []
    (by simp [safe])
  simp only [Sign44.expand,insert44] at ok
  split at ok
  · rename_i len
    have eq := congrArg Subtype.val (Option.some.inj ok)
    dsimp only at eq
    rw [eq] at h
    exact ⟨h.1.1,by rw [← h.2,view,c.property]⟩
  · cases ok

theorem challenge65 (s : Stream.Tape) (k : Nat) :
    ((Stream.sample s k).map Prod.fst).Nodup ∧
    view (Stream.sample s k) = (Stream.indices s k).foldl (step 49 207 (Stream.sign s)) (view []) := by
  have h := trace (tau := 49) (n := 207) rfl (Stream.sign s) (Stream.indices s k) []
    (by simp [safe])
  rw [Stream.sample,insert65]
  exact ⟨h.1.1,h.2⟩

#print axioms challenge44
#print axioms challenge65
end LatticePost.Reference.Ball
