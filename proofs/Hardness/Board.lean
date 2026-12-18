import Hardness.FiniteGap

/-! A direct finite specification of the costed board.
    Coordinates are real. The last bit of a basis index selects the real or
    imaginary component. All offsets below are bit positions, little endian. -/
namespace LatticePost.Fixed
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxRecDepth 4096
attribute [local instance] Semiring.natCast

def wires : Nat := 2^128
instance : NeZero wires := ⟨by decide +kernel⟩
abbrev Pin := Fin wires
abbrev Bits := Tuple wires 2
abbrev Basis := Bits × Fin 2
def basis := product (tuples wires 2) (digits 2)

def atBit (x : Bits) (k : Nat) := if h : k < wires then (x ⟨k,h⟩).val else 0
def chunk (x : Bits) (p n : Nat) :=
  Wire.value (d := 2) (n := n) (fun i => x (Fin.ofNat wires (p+i.val)))
def octet (x : Bits) (p : Nat) : Byte := Fin.ofNat 256 (chunk x p 8)
def bytesAt (x : Bits) (p n : Nat) :=
  List.ofFn (fun i : Fin n => octet x (p + 8*i.val))
def nthBit (bs : List Byte) (i : Nat) :=
  ((bs[i/8]?.getD 0).val / 2^(i%8)) % 2
def addBits (x : Bits) (offset len : Nat) (f : Nat → Nat) : Bits :=
  fun k => if offset ≤ k.val ∧ k.val < offset + len then
    Fin.ofNat 2 ((x k).val + f (k.val-offset)) else x k
def toggle (x : Bits) (k : Pin) : Bits :=
  fun i => if k = i then Fin.ofNat 2 (1 - (x i).val) else x i

-- Mode, tag, and shared payload/packet field. Next come signing reply,
-- public key, query kind, two lengths, input, output, memory address and data.
def busWidth : Nat := 2 + 8 + 3309*8
def reply := busWidth
def keyStart := reply + 1 + 3309*8
def kind := keyStart + 1952*8
def inBuf := kind + 1 + 16 + 16
def outBuf := inBuf + 65535*8
def ptr := outBuf + 65535*8
def reg := ptr + 120
def bank : Nat := 2^127
theorem layout : reg + 128 < bank ∧ bank + 128 * 2^120 = wires ∧
    2 + 8 + 1440*8 ≤ busWidth := by decide +kernel

def start (pk : List Byte) : Bits :=
  addBits (fun _ => 0) keyStart (1952*8) (nthBit pk)
def inject (o : Option (List Byte)) (x : Bits) :=
  match o with
  | none => x
  | some bs => addBits (addBits x reply 1 (fun _ => 1)) (reply+1) (3309*8) (nthBit bs)

def queryAt (x : Bits) : Wire.Request :=
  ((atBit x kind == 1, bytesAt x inBuf (chunk x (kind+1) 16)), chunk x (kind+17) 16)
def answer (f : Source) (x : Bits) : Bits :=
  if chunk x 0 2 = 1 then
    let a := queryAt x
    addBits x outBuf (a.2 * 8) (nthBit (Stream.take (f a.1) a.2))
  else x

-- Canonical labels discard unused bits, including all query data on probes.
abbrev Label := Tuple busWidth 2
def extend (j : Label) : Bits :=
  fun i => if h : i.val < busWidth then j ⟨i.val,h⟩ else 0
def observe (x : Bits) : Label :=
  let len := match chunk x 0 2 with
    | 3 => busWidth
    | 2 => match profile (octet x 2) with
      | some i => 10 + 8 * capacity i
      | none => 10
    | _ => 2
  fun i => if i.val < len then x (Fin.ofNat wires i.val) else 0
def event (j : Label) : Paid.Event :=
  let x := extend j
  match chunk x 0 2 with
  | 1 => .probe
  | 2 => match profile (octet x 2) with
    | some i => .sign ⟨i,fun t => octet x (10+8*t.val)⟩
    | none => .halt
  | 3 => .packet (octet x 2) (bytesAt x 10 3309)
  | _ => .halt

def memory (swap : Bool) (x : Bits) : Bits :=
  let a := bank + 128 * chunk x ptr 120
  fun i =>
    if reg ≤ i.val ∧ i.val < reg+128 then
      let v := atBit x (a+(i.val-reg))
      if swap then Fin.ofNat 2 v else Fin.ofNat 2 ((x i).val + v)
    else if swap = true ∧ a ≤ i.val ∧ i.val < a+128 then
      Fin.ofNat 2 (atBit x (reg+(i.val-a)))
    else x i

inductive Op where
  | x (t : Pin)
  | h (t : Pin)
  | phase (t : Pin)
  | cx (a t : Pin)
  | ccx (a b t : Pin)
  | mem (swap : Bool)

def legal : Op → Prop
  | .cx a t => a ≠ t
  | .ccx a b t => a ≠ b ∧ a ≠ t ∧ b ≠ t
  | _ => True

variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]
abbrev State (R : Type) := Basis → R
omit [LinearOrder R] [OrderedRing R] in
def act (s : R) (g : Op) (v : State R) : State R :=
  fun (x,im) =>
    match g with
    | .x t => v (toggle x t,im)
    | .cx a t => if x a = 1 then v (toggle x t,im) else v (x,im)
    | .ccx a b t => if x a = 1 ∧ x b = 1 then v (toggle x t,im) else v (x,im)
    | .mem swap => v (memory swap x,im)
    | .h t => if x t = 0 then s*(v (x,im) + v (toggle x t,im))
              else s*(v (toggle x t,im) - v (x,im))
    | .phase t => if x t = 0 then v (x,im)
                  else if im = 0 then s*(v (x,0) - v (x,1))
                  else s*(v (x,0) + v (x,1))

abbrev Program := List (Paid.Block Op)
def syntaxOK (p : Program) : Prop := ∀ k ∈ p,
  k.onRead < wires ∧ k.onAccept < wires ∧ k.onReject < wires ∧
  ∀ g ∈ k.ops, legal g

def fits (p : Program) (w r t : Nat) : Prop :=
  syntaxOK p ∧ Paid.size p ≤ w ∧ FullColumn.original w r t ≤ 2^128

#print axioms layout
end
end LatticePost.Fixed
