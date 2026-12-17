import ResourcePaths

/-! Two realizations of the same private override map. All assignments
    have classical addresses and values. Reads may be coherent. -/
namespace LatticePost.Resources
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X O : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

theorem keyEq (x y : Input) : Wire.challengeBytes x = Wire.challengeBytes y ↔ x = y := by
  constructor
  · intro eq
    have h := Wire.disjoint (a := .challenge x) (b := .challenge y) (by simp [Wire.render,eq])
    exact Wire.Role.challenge.inj h
  · intro eq; rw [eq]

/-- Load the records in newest-first order. Visit the tail first and
    swap each matching register into the answer, preserving all displaced
    registers for the inverse traversal. -/
def sweep (x : Input) : View → Seeds → Seeds × View
  | [], v => (v,[])
  | (k,z)::w, v =>
    let (a,tape) := sweep x w v
    if Wire.challengeBytes k = Wire.challengeBytes x then (z,(k,a)::tape) else (a,(k,z)::tape)

def undoSweep (x : Input) : View → Seeds → Seeds × View
  | [], v => (v,[])
  | (k,z)::w, v =>
    let hit := Wire.challengeBytes k = Wire.challengeBytes x
    let (a,tape) := undoSweep x w (if hit then z else v)
    (a,(k,if hit then v else z)::tape)

theorem scanLaw (x : Input) (w : View) (v : Seeds) :
    (sweep x w v).1 = QuantumForgery.answer w x v ∧
    undoSweep x (sweep x w v).2 (sweep x w v).1 = (v,w) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons kv w ih =>
    rcases kv with ⟨k,z⟩
    by_cases eq : k = x
    · subst k; simp [sweep,undoSweep,QuantumForgery.answer,ih.2]
    · simp [sweep,undoSweep,QuantumForgery.answer,keyEq,eq,Ne.symm eq,ih.2]
      exact ih.1

/-- An abstract 256-way trie. Only nodes on written paths need storage.
    The empty-node case represents the zero pointer at every depth. -/
inductive Trie where
  | empty
  | leaf (v : Seeds)
  | branch (children : Byte → Trie)

def child : Trie → Byte → Trie
  | .branch f, i => f i
  | _, _ => .empty

def get : List Byte → Trie → Option Seeds
  | [], .leaf v => some v
  | [], _ => none
  | i::ks, t => get ks (child t i)

def insert : List Byte → Seeds → Trie → Trie
  | [], v, _ => .leaf v
  | i::ks, v, t => .branch (fun j =>
      if i = j then insert ks v (child t i) else child t j)

theorem getInsert (key probe : List Byte) (v : Seeds) (t : Trie)
    (eq : key.length = probe.length) :
    get probe (insert key v t) = if key = probe then some v else get probe t := by
  induction key generalizing probe t with
  | nil => cases probe <;> simp_all [insert,get]
  | cons i ks ih =>
    cases probe with
    | nil => simp at eq
    | cons j ps =>
      simp only [List.length_cons,Nat.succ.injEq] at eq
      by_cases h : i = j
      · subst j; simp [get,insert,child,ih _ _ eq]
      · simp [get,insert,child,h]

def pack : View → Trie
  | [] => .empty
  | (k,v)::w => insert (Wire.challengeBytes k) v (pack w)

theorem trieLaw (w : View) (x : Input) (v : Seeds) :
    (get (Wire.challengeBytes x) (pack w)).getD v = QuantumForgery.answer w x v := by
  have empty (xs : List Byte) : get xs .empty = none := by
    induction xs <;> simp_all [get,child]
  induction w with
  | nil => simp [pack,empty,QuantumForgery.answer]
  | cons kv w ih =>
    rcases kv with ⟨k,z⟩
    rw [pack,getInsert _ _ _ _ (by rw [Wire.challengeSize,Wire.challengeSize])]
    simp only [keyEq]
    by_cases eq : k = x
    · simp [eq,QuantumForgery.answer]
    · simp [eq,Ne.symm eq,QuantumForgery.answer,ih]

/-- Each insertion can allocate a fresh root and one node per byte.
    Counting all old roots covers a persistent implementation too. -/
def nodes : View → Nat
  | [] => 1
  | (k,_)::w => nodes w + (Wire.challengeBytes k).length + 1

theorem nodeCount (w : View) : nodes w = 1 + 833*w.length := by
  induction w with
  | nil => rfl
  | cons kv w ih =>
    rcases kv with ⟨k,z⟩
    rw [nodes,Wire.challengeSize,ih,List.length_cons]
    omega

theorem pointerWidth (w : View) (limit : w.length ≤ 2^104) :
    nodes w < 2^120 ∧ nodes w*256 < 2^128 := by rw [nodeCount]; omega

#print axioms keyEq
#print axioms scanLaw
#print axioms getInsert
#print axioms trieLaw
#print axioms nodeCount
#print axioms pointerWidth
end
end LatticePost.Resources
