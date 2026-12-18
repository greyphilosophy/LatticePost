import WirePacket
import Rounded128

/-!
A costed block interpreter and a translation to Wire.Program.
The fixed hardware is a parameter, common to all programs. See Hardness.Board for
the concrete layout and gates. Stream interpretation is a separate obligation.
An inactive port is represented by a syntactic read with an identity reply.
-/
namespace LatticePost.Paid
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I J K X : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

structure Rotation (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] where
  gate : Gate (coords (R := R) b)
  undo : ∀ v, gate.act (gate.back v) = v

def idle : Rotation b R := ⟨same b, fun _ => rfl⟩

def follow (second first : Rotation b R) : Rotation b R where
  gate := second.gate.after first.gate
  undo := by intro v; simp only [Gate.after,first.undo,second.undo]

inductive Event where
  | halt
  | packet (tag : Byte) (bytes : List Byte)
  | probe
  | sign (p : Payload)

-- The instruction alphabet, measurement bus, query port, reply injection
-- and initial input encoding belong to the device, never to the program.
structure Board (b : Space I n) (R J K : Type) [Field R] [LinearOrder R] [OrderedRing R]
    (l : Nat) where
  start : List Byte → I → R
  norm : ∀ pk, energy (coords b) (start pk) = 1
  instr : K → Rotation b R
  inject : Option (List Byte) → Rotation b R
  bus : Space J l
  label : I → J
  event : J → Event
  addr : I → Wire.Request
  respond : List Byte → Call addr
  fixedBus : ∀ v i, label ((respond v).perm i) = label i
  quiet : ∀ v i, event (label i) ≠ .probe → (respond v).perm i = i

structure Block (K : Type) where
  ops : List K
  onRead : Nat
  onAccept : Nat
  onReject : Nat

def size (code : List (Block K)) := code.foldl (fun n b => n + 1 + b.ops.length) 0
def localPrice (k : Block K) := k.ops.length + 1

variable (d : Board b R J K l) (code : List (Block K))

def cycle (k : Block K) (p : Rotation b R) :=
  k.ops.foldl (fun u x => follow (d.instr x) u) p

def port (r : Nat) (rot : Rotation b R) : ByteRead b R where
  mix := rot.gate
  undo := rot.undo
  address := d.addr
  respond v := if r = 0 then ⟨id,fun _ => rfl,fun _ => rfl⟩ else d.respond v

def choosePC (k : Block K) (reply : Option (List Byte)) :=
  if reply.isSome then k.onAccept else k.onReject

-- Native execution has a local circuit followed by a controlled response.
-- No measurement of a query address occurs.
def step (f : Source) (r : Nat) (u : I → R) : I → R :=
  if r = 0 then u else fun i =>
    u ((d.respond (Stream.take (f (d.addr i).1) (d.addr i).2)).perm i)

theorem stepEq (f : Source) (r : Nat) (rot : Rotation b R) (u : I → R) :
    rawStep (port d r rot) f u = step d f r (rot.gate.act u) := by
  by_cases h : r = 0 <;> funext i <;>
    simp only [port,rawStep,lookup,oracle,Function.comp_apply,step,h,if_true,if_false,id_eq]

theorem quietStep (f : Source) (r : Nat) (u : I → R) (i : I)
    (h : d.event (d.label i) ≠ .probe) : step d f r u i = u i := by
  unfold step
  split
  · rfl
  · exact congrArg u (d.quiet _ i h)

-- The public event can be measured first. Only the probe outcome needs
-- an outside oracle call, even for a superposition of different events.
theorem measured (f : Source) (r : Nat) (u : I → R) (j : J) :
    part d.label j (step d f r u) =
      (if d.event j = .probe then step d f r (part d.label j u) else part d.label j u) := by
  funext i
  by_cases h : d.event j = .probe
  · rw [if_pos h]
    by_cases hz : r = 0
    · simp only [step,if_pos hz]
    · simp only [step,if_neg hz,part,project,d.fixedBus]
  · rw [if_neg h]
    by_cases hj : d.label i = j
    · simp only [part,project,if_pos hj,quietStep d f r u i (by rw [hj]; exact h)]
    · simp only [part,project,if_neg hj]

def translate : Nat → Nat → Nat → Nat → Nat → Rotation b R → Wire.Program b R
  | 0, _, _, _, _, _ => .stop
  | fuel+1, w, r, t, pc, p =>
    match code[pc]? with
    | none => .stop
    | some k =>
      if localPrice k ≤ w then
        let left := w - localPrice k
        .read (port d r (cycle d k p)) <| .see d.bus d.label fun j =>
          match d.event j with
          | .halt => .stop
          | .packet tag xs => submitBytes tag xs
          | .probe =>
            if r = 0 then .stop else translate fuel left (r-1) t k.onRead idle
          | .sign msg =>
            if t = 0 then .stop else attemptBytes msg fun o =>
              translate fuel left r (t-1) (choosePC k o) (d.inject o)
      else .stop

variable (a : Matrix) (rho : Seed) (pub : Ordinary.Public) (sk : Witness) (f : Source)

def run : Nat → Nat → Nat → Nat → Nat → Rotation b R → Issued Payload → (I → R) → R
  | 0, _, _, _, _, _, _, _ => 0
  | fuel+1, w, r, t, pc, p, past, u =>
    match code[pc]? with
    | none => 0
    | some k =>
      if localPrice k ≤ w then
        let left := w - localPrice k
        let state := step d f r ((cycle d k p).gate.act u)
        sum d.bus.xs fun j =>
          let v := part d.label j state
          match d.event j with
          | .halt => 0
          | .packet tag xs => killed (packetWin a rho pub f past tag xs) (energy (coords b) v)
          | .probe =>
            if r = 0 then 0 else run fuel left (r-1) t k.onRead idle past v
          | .sign msg =>
            if t = 0 then 0 else
            avg maskTapes.xs fun x => avg Wide.bundles.xs fun z =>
              let bundle := (trade msg.idx (x,z)).2
              let input := attemptInput f (publicBytes rho pub) msg
              let seed := rawH f (Wide.point a input bundle)
              let rule := Wide.honest a (Recovery.secrets sk) (rawExpand f)
              let signed := rule.check input bundle seed
              let o := signed.map packSig
              let history := record a pub (rawExpand f) past msg signed
              killed (enough (maskWord msg.idx) 1280 x ∧ rawBad f seed = false)
                (run fuel left r (t-1) (choosePC k o) (d.inject o) history v)
      else 0

theorem exactRun (fuel w r t pc : Nat) (p : Rotation b R) (past : Issued Payload) (u : I → R) :
    playBytes a rho pub sk f (translate d code fuel w r t pc p) past u =
    run d code a rho pub sk f fuel w r t pc p past u := by
  induction fuel generalizing w r t pc p past u with
  | zero => rfl
  | succ fuel ih =>
    rw [translate,run]
    cases h : code[pc]? with
    | none => rfl
    | some k =>
      by_cases ok : localPrice k ≤ w
      · simp only [if_pos ok,playBytes,stepEq]
        apply congrArg (sum d.bus.xs)
        funext j
        cases hj : d.event j with
        | halt => rfl
        | packet tag xs => exact packetScore (b := b) (R := R) _ _ _ _ _ _ _ _ _
        | probe =>
          by_cases h : r = 0
          · simp only [if_pos h,playBytes]
          · simp only [if_neg h,ih]
        | sign msg =>
          by_cases h : t = 0
          · simp only [if_pos h,playBytes]
          · simp only [if_neg h,attemptBytes,playBytes,ih]
      · simp only [if_neg ok,playBytes]

theorem fits (fuel w r t pc : Nat) (p : Rotation b R) :
    WithinWire fuel t (translate d code fuel w r t pc p) := by
  induction fuel generalizing w r t pc p with
  | zero => trivial
  | succ fuel ih =>
    rw [translate]
    cases h : code[pc]? with
    | none => trivial
    | some k =>
      by_cases ok : localPrice k ≤ w
      · simp only [if_pos ok,WithinWire,Nat.succ_sub_one]
        refine ⟨by omega,fun j => ?_⟩
        cases d.event j with
        | halt => trivial
        | packet tag xs => exact submitCost _ _ _ _
        | probe =>
          simp only
          split
          · trivial
          · exact ih _ _ _ _ _
        | sign msg =>
          simp only
          split
          · trivial
          · exact ⟨by omega,fun _ => ih _ _ _ _ _⟩
      · simp only [if_neg ok,WithinWire]

def strategy (w r t : Nat) : Wire.Strategy b R (r+t+1) t where
  initial := d.start
  norm := d.norm
  search _ := translate d code (r+t+1) (w - size code) r t 0 idle
  cap _ := fits _ _ _ _ _ _ _ _

def success (w r t : Nat) (e : Aux) := sampleRaw fun z mat small root key =>
  let x := small key.2.1
  let pk := publicKey x (mat key.1)
  killed (ready z key) (avg tables.xs fun h =>
    run d code (mat key.1) key.1 pk x (external e root z h) (r+t+1)
      (w - size code) r t 0 idle [] (d.start (publicBytes key.1 pk)))

theorem score (w r t : Nat) (e : Aux) :
    Wire.success e (strategy d code w r t) = success d code w r t e := by
  simp only [Wire.success,strategy,success,exactRun]

-- A counter for *syntactic* Wire.read slots. It includes silent local stages.
open FullColumn RoundedBridge QuantumTarget

def extendedCeiling := ceiling + 2^124 + 2^114

theorem account {w r t : Nat} (budget : original w r t ≤ 2^128) :
    r+t+1 ≤ 2^106+1 ∧ t ≤ 2^102 ∧ charge w (r+t+1) t ≤ extendedCeiling := by
  rw [RoundedBridge.charge,expandWork]
  unfold original at budget ⊢
  unfold extendedCeiling supplement ceiling
  omega

theorem comparison (w r t : Nat) (coins : Space X m) (aux : X → Aux)
    (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux (strategy d code w r t)) :
    let g := strategy d code w r t
    charge w (r+t+1) t ≤ extendedCeiling ∧
    avg coins.xs (fun x => success d code w r t (aux x)) ≤
      ordinaryScore coins aux (publicReader aux g) +
        2 * gap coins aux (FullColumn.compile aux g) + eps R 39 := by
  obtain ⟨hr,ht,hc⟩ := account budget
  refine ⟨hc,?_⟩
  have h := FullColumn.comparison coins aux (strategy d code w r t) pos hr ht
    (by decide +kernel) (by decide +kernel) (e := 39) ideal (by decide +kernel)
  rw [wireSuccess] at h
  simp only [score] at h
  rw [RoundedBridge.ordinaryEq]
  exact Preorder.le_trans h (OrderedAdd.add_le_add (RoundedBridge.standardBound _ _ _ pos)
    (Preorder.le_refl _))

#print axioms stepEq
#print axioms quietStep
#print axioms measured
#print axioms exactRun
#print axioms fits
#print axioms score
#print axioms account
#print axioms comparison
end
end LatticePost.Paid
