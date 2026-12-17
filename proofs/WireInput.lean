import WireFrame

/-! Exact primitive and input bytes used by each protected stream. -/
namespace LatticePost.Wire
open Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

/-- The Boolean is true for SHAKE128 and false for SHAKE256, as in Address.other. -/
abbrev Raw := Bool × List Byte

inductive Role where
  | root (xi : Seed)
  | matrix (rho : Seed) (i : Fin 30)
  | short (s : ShortSeed) (i : Fin 11)
  | challenge (x : Input)
  | ball (v : Seeds)
  | keyHash (rho : Seed) (p : Ordinary.Public)
  | message (tr : Digest) (p : Payload)

def typed : Role → Address
  | .root xi => .root xi
  | .matrix rho i => .matrix rho i
  | .short s i => .short s i
  | .challenge x => .challenge x
  | .ball v => .ball v
  | .keyHash rho p => .keyHash rho p
  | .message tr p => .message tr (asFrame p)

def matrixBytes (rho : Seed) (i : Fin 30) :=
  List.ofFn rho ++ [⟨i.val%5,by omega⟩,⟨i.val/5,by omega⟩]
def shortBytes (s : ShortSeed) (i : Fin 11) :=
  List.ofFn s ++ [⟨i.val,by omega⟩,0]

def challengeBytes (x : Input) := List.ofFn x.1 ++ octetList 768 x.2
def publicBytes (rho : Seed) (p : Ordinary.Public) :=
  List.ofFn rho ++ octetList 1920 p

def render : Role → Raw
  | .root xi => (false,List.ofFn xi ++ [6,5])
  | .matrix rho i => (true,matrixBytes rho i)
  | .short s i => (false,shortBytes s i)
  | .challenge x => (false,challengeBytes x)
  | .ball v => (false,List.ofFn v)
  | .keyHash rho p => (false,publicBytes rho p)
  | .message tr p => (false,messageBytes tr p)

theorem commitmentWidth : (16 : Nat)^1536 = 256^768 := by decide +kernel
theorem publicWidth : (1024 : Nat)^1536 = 256^1920 := by decide +kernel

theorem publicRound (p : Ordinary.Public) :
    emit 1024 (by decide) 1536 (value (octets 1920 p)) = p :=
  packRound p _ (Nat.le_of_eq publicWidth)

theorem commitmentRound (x : Digits) :
    emit 16 (by decide) 1536 (value (octets 768 x)) = x :=
  packRound x _ (Nat.le_of_eq commitmentWidth)

theorem publicSize (rho : Seed) (p : Ordinary.Public) : (publicBytes rho p).length = 1952 := by
  simp only [publicBytes,octetListEq,List.length_append,List.length_ofFn]

theorem challengeSize (x : Input) : (challengeBytes x).length = 832 := by
  simp only [challengeBytes,octetListEq,List.length_append,List.length_ofFn]

/-- Candidates are only hints. The final parser re-encodes and checks
    every byte, including literal prefixes, suffixes and field lengths. -/
def matrixCandidate (xs : List Byte) : Option Role :=
  match xs.drop 32 with
  | [col,row] =>
    if h : col.val + 5*row.val < 30 then some (.matrix (front 32 xs) ⟨_,h⟩) else none
  | _ => none

def shortCandidate (xs : List Byte) : Option Role :=
  match xs.drop 64 with
  | [k,_] => if h : k.val < 11 then some (.short (front 64 xs) ⟨_,h⟩) else none
  | _ => none

def messageCandidate (xs : List Byte) : Option Role :=
  match ((xs.drop 64).drop 2).drop label.length with
  | [] => none
  | t::data => (profile t).map fun i => .message (front 64 xs) ⟨i,front (capacity i) data⟩

def candidate (x : Raw) : Option Role :=
  let xs := x.2
  if x.1 then matrixCandidate xs
  else if xs.length = 34 then some (.root (front 32 xs))
  else if xs.length = 48 then some (.ball (front 48 xs))
  else if xs.length = 66 then shortCandidate xs
  else if xs.length = 832 then some (.challenge (front 64 xs,
    emit 16 (by decide) 1536 (value (front 768 (xs.drop 64)))))
  else if xs.length = 1952 then some (.keyHash (front 32 xs)
    (emit 1024 (by decide) 1536 (value (front 1920 (xs.drop 32)))))
  else messageCandidate xs

theorem matrixRow (rho : Seed) (i : Fin 30) :
    matrixCandidate (matrixBytes rho i) = some (.matrix rho i) := by
  have eq : i.val % 5 + 5*(i.val/5) = i.val := Nat.mod_add_div _ _
  simp only [matrixCandidate,matrixBytes,afterPrefix,readPrefix,eq,dif_pos i.isLt]

theorem shortIndex (s : ShortSeed) (i : Fin 11) :
    shortCandidate (shortBytes s i) = some (.short s i) := by
  simp only [shortCandidate,shortBytes,afterPrefix,readPrefix,dif_pos i.isLt]

theorem messageRound (tr : Digest) (p : Payload) :
    messageCandidate (messageBytes tr p) = some (.message tr p) := by
  rw [messageCandidate,messageBytes,List.append_assoc,afterPrefix,readPrefix]
  have two (ys : List Byte) : ([0,0] ++ ys).drop 2 = ys := rfl
  simp only [two,framed,List.drop_left,profileCode,Option.map,wholePrefix]

theorem candidateRound (a : Role) : candidate (render a) = some a := by
  cases a with
  | matrix rho i => exact matrixRow rho i
  | root xi =>
    change some (Role.root (front 32 (List.ofFn xi ++ [6,5]))) = _
    rw [readPrefix]
  | short s i =>
    have len : (shortBytes s i).length = 66 := by simp [shortBytes]
    simp [candidate,render,len,shortIndex]
  | ball v =>
    change some (Role.ball (front 48 (List.ofFn v))) = _
    rw [wholePrefix]
  | challenge x =>
    simp only [candidate,render,challengeSize,Bool.false_eq_true,if_false,
      show 832 ≠ 34 by decide,show 832 ≠ 48 by decide,show 832 ≠ 66 by decide,if_true]
    simp only [challengeBytes,octetListEq,readPrefix,afterPrefix,wholePrefix,commitmentRound]
  | keyHash rho p =>
    simp only [candidate,render,publicSize,Bool.false_eq_true,if_false,
      show 1952 ≠ 34 by decide,show 1952 ≠ 48 by decide,show 1952 ≠ 66 by decide,
      show 1952 ≠ 832 by decide,if_true]
    simp only [publicBytes,octetListEq,readPrefix,afterPrefix,wholePrefix,publicRound]
  | message tr p =>
    have l := lengths p.idx
    have len := messageSize tr p
    simp only [candidate,render,Bool.false_eq_true,if_false,
      show (messageBytes tr p).length ≠ 34 by omega,
      show (messageBytes tr p).length ≠ 48 by omega,
      show (messageBytes tr p).length ≠ 66 by omega,
      show (messageBytes tr p).length ≠ 832 by omega,
      show (messageBytes tr p).length ≠ 1952 by omega,messageRound]

#print axioms publicRound
#print axioms commitmentRound
#print axioms matrixRow
#print axioms shortIndex
#print axioms messageRound
#print axioms candidateRound
end
end LatticePost.Wire
