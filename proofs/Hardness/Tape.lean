import Hardness.Information
/-! Executable reference semantics. One three-bit instruction per opcode.
    Input and output are bytes. Printing costs eight ticks. A program with
    an unmatched bracket is malformed, even in an unexecuted branch. -/
namespace ProofInfo.VM
abbrev Code := List (Fin 8)
def bits (width x : Nat) := (List.range width).reverse.map (fun i => x.testBit i)
def dump (w : Word) : List Bool := false :: w.flatMap (fun x => bits 8 x.toNat)
def compileOps (q : Code) : List Bool := true :: q.flatMap (fun op => bits 3 op.val)

theorem dumpSize (w : Word) : (dump w).length = 1+8*w.length := by
  unfold dump
  suffices h : (w.flatMap (fun x => bits 8 x.toNat)).length = 8*w.length by
    rw [List.length_cons,h,Nat.add_comm]
  induction w with
  | nil => rfl
  | cons h t ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp only [bits,List.length_reverse,List.length_map,List.length_range,Nat.add_comm]

theorem sourceSize (q : Code) : (compileOps q).length = 1+3*q.length := by
  unfold compileOps
  suffices h : (q.flatMap (fun x => bits 3 x.val)).length = 3*q.length by
    rw [List.length_cons,h,Nat.add_comm]
  induction q with
  | nil => rfl
  | cons h t ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp only [bits,List.length_reverse,List.length_map,List.length_range,Nat.add_comm]

def labels (q : Code) : Option (Array Nat) := do
  let mut opens : List Nat := []
  let mut jumps := Array.replicate q.length 0
  let mut i := 0
  for c in q do
    if c.val == 6 then opens := i::opens
    if c.val == 7 then
      let p::ps := opens | return ← none
      opens := ps
      jumps := (jumps.set! p i).set! i p
    i := i+1
  guard opens.isEmpty
  return jumps

structure Config where
  pc : Nat := 0
  -- Heads of the two lists are the adjacent cells. Unallocated cells are 0.
  left : Word := []
  focus : UInt8 := 0
  right : Word := []
  unread : Word
  rev : Word := []
  elapsed : Nat := 0

def step (s : Config) (c : Fin 8) (jump : Nat) : Config :=
  let next := { s with pc := s.pc+1, elapsed := s.elapsed + 1 }
  match c.val with
  | 0 => { next with left := s.focus::s.left, focus := s.right.headD 0, right := s.right.tail }
  | 1 => { next with right := s.focus::s.right, focus := s.left.headD 0, left := s.left.tail }
  | 2 => { next with focus := s.focus + 1 }
  | 3 => { next with focus := s.focus - 1 }
  | 4 => { next with focus := s.unread.headD 0, unread := s.unread.tail }
  | 5 => { next with rev := s.focus::s.rev, elapsed := s.elapsed+8 }
  | 6 => if s.focus == 0 then { next with pc := jump+1 } else next
  | _ => if s.focus != 0 then { next with pc := jump+1 } else next

def loop (ops : Array (Fin 8)) (jm : Array Nat) (limit : Nat) :
    Nat → Config → Option (Word × Nat)
  | 0, _ => none
  | k+1, s =>
    if s.elapsed > limit then none
    else match ops[s.pc]? with
      | none => some (s.rev.reverse, max 1 s.elapsed)
      | some c => loop ops jm limit k (step s c jm[s.pc]!)

def execute (input : Word) (q : Code) (ticks : Nat) : Option (Word × Nat) := do
  guard (ticks > 0)
  let jm ← labels q
  loop q.toArray jm ticks (ticks+1) { unread := input }

def Plays (x : Word) (q : Code) (w : Word) (t : Nat) :=
  execute x q t = some (w,t)

def branch : Tape :=
  fun x n w t => ∃ q, q.length = n ∧ Plays x q w t

def U : Runs := fun x p w t =>
  (p = dump w ∧ t = max 1 (8*w.length)) ∨
  ∃ q, p = compileOps q ∧ Plays x q w t

theorem stepRate (s : Config) (c : Fin 8) (j : Nat) (h : 8*s.rev.length ≤ s.elapsed) :
    8*(step s c j).rev.length ≤ (step s c j).elapsed := by
  unfold step
  dsimp only
  split <;> first | (simp only [List.length_cons]; omega) | (split <;> simp only <;> omega)

theorem loopRate (ops : Array (Fin 8)) (jm : Array Nat) (limit fuel : Nat)
    (s : Config) (h : 8*s.rev.length ≤ s.elapsed) (w : Word) (t : Nat)
    (r : loop ops jm limit fuel s = some (w,t)) : 8*w.length ≤ t := by
  induction fuel generalizing s with
  | zero => simp [loop] at r
  | succ k ih =>
    rw [loop] at r
    split at r
    · contradiction
    · split at r
      · simp only [Option.some.injEq,Prod.mk.injEq] at r
        rcases r with ⟨rfl,rfl⟩
        rw [List.length_reverse]
        omega
      · exact ih _ (stepRate s _ _ h) r

theorem format : Form U branch := by
  intro x p w t r
  rcases r with ⟨rfl,rfl⟩ | ⟨q,rfl,z⟩
  · exact ⟨Nat.le_max_right _ _,Or.inl (dumpSize w).symm⟩
  · refine ⟨?_,Or.inr ⟨q.length,sourceSize q,q,rfl,z⟩⟩
    unfold Plays execute at z
    cases h : labels q with
    | none => simp [h] at z
    | some jm =>
      by_cases l : t > 0
      · simp [h,l,guard] at z
        exact loopRate q.toArray jm t (t+1) {unread := x} (Nat.le_refl 0) w t z
      · simp [l,guard] at z; cases z

theorem cutoff {V : Test} {x : Word}
    (short : ∀ w, w.length ≤ 4 → ¬V x w)
    (long : ∀ q : Code, q.length ≤ 12 → ∀ w t, 5 ≤ w.length →
       t ≤ 2^(45-(1+3*q.length)) → Plays x q w t → ¬V x w) : Lower U V x 46 := by
  apply audited format short
  rintro _ h w t size price ⟨q,rfl,r⟩
  exact long q h w t size price r

#print axioms format
#print axioms cutoff
end ProofInfo.VM
