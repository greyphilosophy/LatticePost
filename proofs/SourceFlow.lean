/-! Source-level leakage contracts for fixed public inputs and an explicit
    stream of environmental events and released decisions. Slot zero supplies
    opaque private operands. Slot one is the observation port. -/
namespace LatticePost.SourceFlow

structure Rule where
  dest : Nat
  args : List Nat
  deriving DecidableEq, Repr

structure Certificate where
  hidden : List Nat
  rules : List Rule

def publicSlot (c : Certificate) (i : Nat) : Bool :=
  i != 0 && !(c.hidden.contains i)

def safe (c : Certificate) (r : Rule) : Bool :=
  !(publicSlot c r.dest) || r.args.all (publicSlot c)

def checked (c : Certificate) : Bool :=
  publicSlot c 1 && c.rules.all (safe c)

abbrev Store := Nat → Nat
def Agree (c : Certificate) (x y : Store) : Prop :=
  ∀ i, publicSlot c i = true → x i = y i

/-- Pure local computations may depend on their listed inputs and on a
    shared environment value. The latter includes explicit releases only
    where the source policy permits them. -/
structure Op where
  rule : Rule
  compute : List Nat → Nat → Nat
  next : Option Nat → Nat

def Op.value (o : Op) (x : Store) (event : Nat) :=
  o.compute (o.rule.args.map x) event

def Op.output (o : Op) (x : Store) (event : Nat) : Option Nat :=
  if o.rule.dest == 1 then some (o.value x event) else none

def Op.update (o : Op) (x : Store) (event secret : Nat) : Store :=
  fun i => if i == 0 then secret else
    if i == o.rule.dest then o.value x event else x i

theorem oneStep (c : Certificate) (ok : checked c = true)
    (o : Op) (member : o.rule ∈ c.rules)
    (x y : Store) (same : Agree c x y) (e a b : Nat) :
    o.output x e = o.output y e ∧ Agree c (o.update x e a) (o.update y e b) := by
  obtain ⟨port, all⟩ := Bool.and_eq_true_iff.mp ok
  have good := List.all_eq_true.mp all o.rule member
  have equal : publicSlot c o.rule.dest = true → o.value x e = o.value y e := by
    intro low
    simp only [safe, low, Bool.not_true, Bool.false_or] at good
    have eq : o.rule.args.map x = o.rule.args.map y := by
      apply List.map_congr_left
      intro i hi
      exact same i (List.all_eq_true.mp good i hi)
    simp only [Op.value, eq]
  constructor
  · unfold Op.output
    split
    · rename_i h
      rw [equal (by rw [beq_iff_eq.mp h]; exact port)]
    · rfl
  · intro i hi
    have nz : (i == 0) = false := by
      have := (Bool.and_eq_true_iff.mp hi).1
      simpa using this
    simp only [Op.update, nz, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h
      exact equal (by rw [← beq_iff_eq.mp h]; exact hi)
    · exact same i hi

abbrev Program := Nat → Option Op

def covered (c : Certificate) (p : Program) : Prop :=
  ∀ pc o, p pc = some o → o.rule ∈ c.rules

/-- A trace includes every visited control location and every observed
    operand. Execution stops on a halt or when the step budget runs out. -/
def run (p : Program) (env priv : Nat → Nat) :
    Nat → Nat → Store → List (Nat × Option Nat)
  | 0, _, _ => []
  | n+1, pc, x =>
    match p pc with
    | none => []
    | some o =>
      let v := o.output x (env 0)
      (pc, v) :: run p (fun i => env (i+1)) (fun i => priv (i+1)) n
        (o.next v) (o.update x (env 0) (priv 0))

theorem equalTraces (c : Certificate) (ok : checked c = true)
    (p : Program) (cover : covered c p) (fuel pc : Nat)
    (events a b x y : Store) (same : Agree c x y) :
    run p events a fuel pc x = run p events b fuel pc y := by
  induction fuel generalizing pc events a b x y with
  | zero => rfl
  | succ n ih =>
    cases h : p pc with
    | none => simp [run, h]
    | some o =>
      have step := oneStep c ok o (cover pc o h) x y same (events 0) (a 0) (b 0)
      simp only [run, h, step.1]
      exact congrArg (List.cons _) (ih _ _ _ _ _ _ step.2)

/-- Sanity checks use synthetic data flow only. -/
example : checked ⟨[2,3], [⟨2,[0]⟩, ⟨3,[2]⟩, ⟨1,[3]⟩]⟩ = false := by decide
example : checked ⟨[], [⟨2,[0]⟩, ⟨1,[2]⟩]⟩ = false := by decide
example : checked ⟨[1], [⟨1,[0]⟩]⟩ = false := by decide
example : checked ⟨[2], [⟨2,[0]⟩, ⟨1,[3]⟩]⟩ = true := by decide

#print axioms oneStep
#print axioms equalTraces
end LatticePost.SourceFlow
