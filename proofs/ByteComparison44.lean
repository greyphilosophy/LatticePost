import ByteReader44
import PackedLoops
import WordComparison44

/-! Compare the finite arithmetic trial and raw byte verifier with the
    typed game. Outside the 32-byte challenge prefixes the hash source
    is an arbitrary fixed function of the public inputs. -/
namespace LatticePost.Sign44.Security
open Lean.Grind PointMass Classical Hidden Coherent
open Adaptive (avg avgAdd avgSub avgConst avgLe avgSwap avgMul)
noncomputable section
set_option exponentiation.threshold 48000
attribute [local instance] Semiring.natCast
variable {R I : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open Stream (Byte)
open Wire (Source)

variable (a : Matrix) (sk : Secrets) (p : Public) (rho : Rho) (src : Source)
  (f : Expand)

def byteRecord (past : List Recall44.Packet) (m : Payload) :
    Option (List Byte) → List Recall44.Packet
  | none => past
  | some sig => (Wire.code m.idx,sig)::past

theorem recordEq (past : Log) (m : Payload) (o : Option Signature) :
    byteRecord (past.map Entry.packet) m (o.map packSig) =
      (record past m o).map Entry.packet := by cases o <;> rfl

def byteGame : ByteSearch b R → List Recall44.Packet → (I → R) → R
  | .stop, _, _ => 0
  | .submit raw, past, u =>
    value (Recall44.recallWin (ordinary a (pkBytes rho p) src f) past raw) (energy (coords b) u)
  | .read r next, past, u => byteGame next past ((rawGate src r).act u)
  | .see bs lab next, past, u => sum bs.xs fun j => byteGame (next j) past (part lab j u)
  | .attempt m next, past, u =>
    avg maskTapes.xs fun x =>
      ((Packed.trial a sk src (pkBytes rho p) m.idx m.msg x).map fun o =>
        byteGame (next (o.map Packed.serialize)) (byteRecord past m (o.map Packed.serialize)) u).getD 0

theorem trialAt (h : Oracle) (m : Payload) (x : RandomMask) :
    Packed.trial a sk (supply src h) (pkBytes rho p) m.idx m.msg x =
      run a sk (ball src) (askFor (withDigest a p rho src f) m) h x := by
  rw [Packed.trialEq,Machine.trialEq,expansionAt,tableAt,byteRequest,payloadAt src h rho p m]
  rfl

theorem byteGameEq (h : Oracle) (tree : ByteSearch b R) (past : Log) (u : I → R) :
    byteGame a sk p rho (supply src h) f tree (past.map Entry.packet) u =
    finiteGame (withDigest a p rho src f) sk (ball src) (compileBytes src tree) past h u := by
  induction tree generalizing past u with
  | stop => rfl
  | submit raw =>
    rw [byteGame,compileBytes]
    cases he : parse raw with
    | none => simp [rawWin,he,value,finiteGame]
    | some e => simp [rawWin,he,finiteGame]
  | read r next ih =>
    rw [byteGame,compileBytes,finiteGame,readerEq]
    exact ih _ _
  | see bs lab next ih =>
    rw [byteGame,compileBytes,finiteGame]
    exact congrArg (sum bs.xs) (funext fun j => ih j _ _)
  | attempt m next ih =>
    rw [byteGame,compileBytes,finiteGame]
    apply congrArg (avg maskTapes.xs)
    funext x
    rw [show Packed.serialize = packSig from funext Packed.serializeEq,trialAt a sk p rho src f h m x]
    rw [show (withDigest a p rho src f).a = a by rfl]
    cases run a sk (ball src) (askFor (withDigest a p rho src f) m) h x with
    | none => rfl
    | some o =>
      simp only [Option.map_some,Option.getD_some,recordEq]
      exact ih _ _ _

structure Interface (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] where
  rho : Matrix → Public → Rho
  source : Matrix → Public → Source
  expand : Matrix → Public → Expand
  agrees : ∀ a p, Security.agrees (ball (source a p)) (expand a p)
  strategy : Matrix → Public → ByteSearch b R
  start : Matrix → Public → I → R
  norm : ∀ a p, energy (coords b) (start a p) = 1
  fit : ∀ a p, Limits (2^128) (2^128) (strategy a p)

variable (api : Interface b R)

def Interface.plan : Plan b R where
  expand := api.expand
  digest a p := digestBytes (api.source a p) (pkBytes (api.rho a p) p)
  strategy a p := compileBytes (api.source a p) (api.strategy a p)
  start := api.start
  norm := api.norm
  fit a p := fitsBytes _ _ (api.fit a p)

def byteSuccess :=
  avg shortKeys.xs fun x => avg setups.xs fun matrix =>
    let secret := fromTape x
    let pub := compress (relation matrix secret)
    avg tables.xs fun h =>
      byteGame matrix secret pub (api.rho matrix pub) (supply (api.source matrix pub) h)
        (api.expand matrix pub) (api.strategy matrix pub) [] (api.start matrix pub)

theorem byteSuccessEq :
    byteSuccess api = finiteSuccess api.plan (fun a p => ball (api.source a p)) := by
  apply congrArg (avg shortKeys.xs); funext x
  apply congrArg (avg setups.xs); funext matrix
  apply congrArg (avg tables.xs); funext h
  let pub := compress (relation matrix (fromTape x))
  exact byteGameEq matrix (fromTape x) pub (api.rho matrix pub) (api.source matrix pub)
    (api.expand matrix pub) h (api.strategy matrix pub) [] (api.start matrix pub)

theorem byteComparison :
    byteSuccess api ≤ ordinaryWords api.plan +
      advantage (wordTest api.plan plain) + advantage (reround (wordTest api.plan plain)) +
      structured (wordTest api.plan digestEvent) + structured (wordTest api.plan matrixEvent) +
      eps 286 := by
  rw [byteSuccessEq]
  exact wordComparison _ _ api.agrees

#print axioms recordEq
#print axioms trialAt
#print axioms byteGameEq
#print axioms byteSuccessEq
#print axioms byteComparison
end
end LatticePost.Sign44.Security
