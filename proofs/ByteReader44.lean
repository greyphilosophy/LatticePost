import Domain44

/-! Arbitrary byte inputs and requested XOF prefix lengths. One routed
    coherent read suffices, including superpositions of unrecognized
    inputs and valid challenges. The non-challenge source is fixed. -/
namespace LatticePost.Sign44.Security
open Lean.Grind PointMass Classical Hidden Coherent
open Adaptive (avg avgAdd avgSub avgConst avgLe avgSwap avgMul)
noncomputable section
set_option exponentiation.threshold 48000
attribute [local instance] Semiring.natCast
variable {R I : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open Stream (Byte Tape prepend first headBytes)
open Wire (Raw Source)

abbrev ByteQuery := Raw × Nat
abbrev ByteRead (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] :=
  Read b R ByteQuery (List Byte)

def prefixAt (src : Source) (q : ByteQuery) := List.ofFn (first q.2 (src q.1))
def useValue (src : Source) (v : Seeds) (q : ByteQuery) :=
  let output := if active q.1 then prepend v (fun i => src q.1 (32+i)) else src q.1
  List.ofFn (first q.2 output)

def reader (src : Source) (r : ByteRead b R) : Reader b R where
  mix := r.mix
  undo := r.undo
  address i := key (r.address i).1
  respond v := {
    perm i := (r.respond (useValue src v (r.address i))).perm i
    twice := by intro i; rw [(r.respond _).fixed i,Call.twice]
    fixed := by intro i; rw [(r.respond _).fixed i] }

def rawGate (src : Source) (r : ByteRead b R) :=
  (oracle b (Hidden.lookup r (prefixAt src))).after r.mix

theorem readerEq (src : Source) (h : Oracle) (r : ByteRead b R) :
    rawGate (supply src h) r = Coherent.gate (reader src r) h := rfl

def withDigest (a : Matrix) (p : Public) (rho : Rho) (src : Source) (f : Expand) : Context :=
  ⟨a,p,f,digestBytes src (pkBytes rho p)⟩

theorem rawWin (a : Matrix) (p : Public) (rho : Rho) (src : Source) (f : Expand)
    (past : Log) (h : Oracle) (raw : Recall44.Packet) :
    Recall44.recallWin (ordinary a (pkBytes rho p) (supply src h) f)
      (past.map Entry.packet) raw ↔
    ∃ e, parse raw = some e ∧ win (withDigest a p rho src f) past h e := by
  have eq := wireEvent (withDigest a p rho (supply src h) f) past h raw
  simp only [Recall44.recallWin,ordinary,pkSize,pkRound,tableAt,true_and,withDigest] at eq ⊢
  rw [eq]
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  unfold win
  apply and_congr_right
  intro good
  simp only [address,Entry.frame,digestAt src h rho p e.tag e.body (decodedSize e good.2.1)]

inductive ByteSearch (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | stop
  | submit (raw : Recall44.Packet)
  | read (r : ByteRead b R) (next : ByteSearch b R)
  | see {B : Type} {l : Nat} (bs : Space B l) (label : I → B) (next : B → ByteSearch b R)
  | attempt (m : Payload) (next : Option (List Byte) → ByteSearch b R)

def Limits : Nat → Nat → ByteSearch b R → Prop
  | _, _, .stop => True
  | q, _, .submit _ => 0 < q
  | q, t, .read _ next => 0 < q ∧ Limits (q-1) t next
  | q, t, .see _ _ next => ∀ j, Limits q t (next j)
  | q, t, .attempt _ next => 0 < t ∧ ∀ o, Limits q (t-1) (next o)

def compileBytes (src : Source) : ByteSearch b R → Search b R
  | .stop => .stop
  | .submit raw => match parse raw with
    | none => .stop
    | some e => .submit e
  | .read r next => .read (reader src r) (compileBytes src next)
  | .see bs lab next => .see bs lab fun j => compileBytes src (next j)
  | .attempt m next => .attempt m fun o => compileBytes src (next (o.map packSig))

theorem fitsBytes (src : Source) (tree : ByteSearch b R) {q t : Nat}
    (fit : Limits q t tree) : Within q t (compileBytes src tree) := by
  induction tree generalizing q t with
  | stop => trivial
  | submit raw =>
    rw [compileBytes]
    split
    · trivial
    · exact fit
  | read r next ih =>
    rw [Limits] at fit
    exact ⟨fit.1,ih fit.2⟩
  | see bs lab next ih =>
    rw [Limits] at fit
    exact fun j => ih j (fit j)
  | attempt m next ih =>
    rw [Limits] at fit
    exact ⟨fit.1,fun o => ih _ (fit.2 _)⟩

#print axioms readerEq
#print axioms rawWin
#print axioms fitsBytes
end
end LatticePost.Sign44.Security
