import Hardness.Board

/-!
A closed proposition for one specified finite board. The experiment reuses
the project's setup distribution, signing rule and actual packet predicate.
We specify the action on coordinates directly to avoid quantifying over
devices of unknown availability or giving free precomputation to a device.
-/
namespace LatticePost.Fixed
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
attribute [local instance] Semiring.natCast

-- Independent raw keys, including a primitive byte and two length bytes.
abbrev RawIndex := Bytes 65538
def rawIndex (a : Address) : RawIndex :=
  let p := (encodeAddress a).getD (false,[])
  fun k => match k.val with
    | 0 => if p.1 then 1 else 0
    | 1 => Fin.ofNat 256 (p.2.length % 256)
    | 2 => Fin.ofNat 256 (p.2.length / 256)
    | j+3 => p.2[j]?.getD 0

def tailBase := FiniteGap.productTo 49
instance : NeZero tailBase := ⟨by unfold tailBase; have := FiniteGap.tailSize; omega⟩
abbrev RowDraw := Bytes 65535 × Tuple 49 tailBase
abbrev Randomness := RawIndex → RowDraw
def coins := tab (tuples 65538 256) (product (tuples 65535 256) (tuples 49 tailBase))

-- On a ball stream, the first 65535 raw bytes are the entire observable
-- prefix. Past it only the accepted indices matter to the verifier.
def initialTape (d : RowDraw) : Stream.Tape := prepend d.1 (fun _ => 0)
def completed (d : RowDraw) : Stream.Tape := fun n =>
  if n < 65535 then initialTape d n else
    let j := (sample (initialTape d) (65535-8)).length + (n-65535)
    if hj : j < 49 then Fin.ofNat 256 ((d.2 ⟨j,hj⟩).val % (208+j)) else 0

def extras (u : Randomness) : Aux where
  draw v := first 256 (initialTape (u (rawIndex (.ball v))))
  tail a := match a with
    | .ball _ => fun n => completed (u (rawIndex a)) (256+n)
    | _ => initialTape (u (rawIndex a))

theorem ballPrefix (u : Randomness) (v : Seeds) (i : Nat) (hi : i < 65535) :
    ballTape (extras u) v i = initialTape (u (rawIndex (.ball v))) i := by
  unfold ballTape prepend
  split
  · rfl
  · rename_i h
    change completed _ (256+(i-256)) = _
    rw [show 256+(i-256)=i by omega, completed, if_pos hi]

theorem exactDigit : ∀ i : Fin 49, tailBase % (208+i.val) = 0 := by decide +kernel

variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]
def initial (pk : List Byte) : State R :=
  fun i => if i = (start pk,0) then 1 else 0
def circuit (s : R) (ops : List Op) (v : State R) :=
  ops.foldl (fun u g => act s g u) v
def label (i : Basis) := observe i.1
def labels := tuples busWidth 2
def injectState (o : Option (List Byte)) (v : State R) : State R :=
  fun i => v (inject o i.1,i.2)
def readState (f : Source) (r : Nat) (v : State R) : State R :=
  if r = 0 then v else fun i => v (answer f i.1,i.2)

variable (s : R) (p : Program) (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
variable (sk : Witness) (f : Source)

-- Each continuing transition consumes one read or signing slot. A measurement
-- projects on the canonical event, never on a coherent address.
def run : Nat → Nat → Nat → Nat → Nat → Issued Payload → State R → R
  | 0, _, _, _, _, _, _ => 0
  | fuel+1, w, r, t, pc, past, u =>
    match p[pc]? with
    | none => 0
    | some k =>
      if Paid.localPrice k ≤ w then
        let left := w - Paid.localPrice k
        let state := readState f r (circuit s k.ops u)
        sum labels.xs fun j =>
          let v := part label j state
          match event j with
          | .halt => 0
          | .packet tag xs => killed (packetWin a rho pub f past tag xs) (energy (coords basis) v)
          | .probe =>
            if r = 0 then 0 else run fuel left (r-1) t k.onRead past v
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
                (run fuel left r (t-1) (Paid.choosePC k o) history (injectState o v))
      else 0

def score (w r t : Nat) (e : Aux) := sampleRaw fun z mat small root key =>
  let x := small key.2.1
  let pk := publicKey x (mat key.1)
  killed (ready z key) (avg tables.xs fun h =>
    run s p (mat key.1) key.1 pk x (external e root z h) (r+t+1)
      (w - Paid.size p) r t 0 [] (initial (publicBytes key.1 pk)))

def probability (w r t : Nat) :=
  avg coins.xs fun u => score s p w r t (extras u)

-- The coefficient s is the positive square root of 1/2. Every ordered
-- field containing it gives the same sign on finite expressions over Q(s).
-- Multiplication by 2 avoids an ambiguous comparison at equality.
def Hard : Prop :=
  ∀ (F : Type) [Field F] [LinearOrder F] [OrderedRing F] (c : F),
    0 < c → 2*c*c = 1 → ∀ (prog : Program) (w r t : Nat),
      fits prog w r t → 2 * probability c prog w r t < 1

#print axioms ballPrefix
#print axioms exactDigit
#print axioms Hard
end
end LatticePost.Fixed
