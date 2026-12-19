import Binding44

/-! Strong novelty is tested on the tag and complete signature bytes.
    The most recent write controls a repeated verification address. -/
namespace LatticePost.Sign44.Security
open PointMass Classical
open Stream (Byte)
open Seeded (Bytes)
noncomputable section

structure Payload where
  idx : Profile
  msg : Bytes (Codec44.capacity idx)

structure Entry where
  tag : Byte
  body : List Byte
  sig : Signature

def Entry.packet (z : Entry) : Recall44.Packet := (z.tag, packSig z.sig)
def Entry.frame (z : Entry) := Recall44.frame z.tag z.body
def issued (m : Payload) (s : Signature) : Entry :=
  ⟨Wire.code m.idx,List.ofFn m.msg,s⟩

abbrev Log := List Entry
def record (past : Log) (m : Payload) : Option Signature → Log
  | none => past
  | some s => issued m s :: past

structure Context where
  a : Matrix
  pub : Public
  f : Expand
  digest : List Byte → Digest

variable (ctx : Context)

def askFor (m : Payload) := request m.idx m.msg (ctx.digest (framed m.idx m.msg))

def address (e : Entry) : Input :=
  (ctx.digest e.frame, publicPoint ctx.a ctx.pub (ctx.f e.sig.1) e.sig)

def accepts (base : Oracle) (e : Entry) :=
  allowed e.sig ∧ e.sig.1 = base (address ctx e)

def eligible (past : Log) (e : Entry) :=
  allowed e.sig ∧ Recall44.decode e.packet = some e.body ∧ e.packet ∉ past.map Entry.packet

def win (past : Log) (h : Oracle) (e : Entry) :=
  eligible past e ∧ e.sig.1 = h (address ctx e)

/-- Any winning byte submission can be read as an entry. Invalid encodings
    are rejected. No assumption that the sender supplied a decoded frame. -/
def parse (p : Recall44.Packet) : Option Entry := do
  let body ← Recall44.decode p
  let s ← parseSig p.2
  return ⟨p.1,body,s⟩

theorem wireEvent (past : Log) (h : Oracle) (p : Recall44.Packet) :
    Recall44.recallWin (fun pair => ∃ s, parseSig pair.2 = some s ∧
      s.1 = h (ctx.digest pair.1,publicPoint ctx.a ctx.pub (ctx.f s.1) s))
      (past.map Entry.packet) p ↔ ∃ e, parse p = some e ∧ win ctx past h e := by
  constructor
  · rintro ⟨body,d,⟨s,ps,hs⟩,fresh⟩
    change parseSig p.2 = some s at ps
    have a := (parseSigIff _ _).mp ps
    let e : Entry := ⟨p.1,body,s⟩
    have ep : e.packet = p := Prod.ext rfl a.2
    exact ⟨e,by simp [parse,d,ps,e],⟨a.1,by rw [ep]; exact d,by rw [ep]; exact fresh⟩,hs⟩
  · rintro ⟨e,pe,⟨_,_,fresh⟩,eq⟩
    cases d : Recall44.decode p with
    | none => simp [parse,d] at pe
    | some body =>
      cases ps : parseSig p.2 with
      | none => simp [parse,d,ps] at pe
      | some s =>
        simp only [parse,d,ps,Option.bind_eq_bind,Option.bind,Option.pure_def,Option.some.injEq] at pe
        subst e
        have ep : (Entry.mk p.1 body s).packet = p :=
          Prod.ext rfl ((parseSigIff _ _).mp ps).2
        exact ⟨body,d,⟨s,ps,eq⟩,ep ▸ fresh⟩

/-- An ordinary verifier receives only the explicit frame and canonical
    signature. It has no interval predicate or signing history. -/
theorem ordinaryEvent (a : Matrix) (rho : Rho) (p : Public) (src : Wire.Source)
    (f : Expand) (e : Entry) (ok : allowed e.sig) :
    ordinary a (pkBytes rho p) src f (e.frame,packSig e.sig) ↔
    accepts ⟨a,p,f,digestBytes src (pkBytes rho p)⟩ (challengeHash src) e := by
  have r := (parseSigIff _ _).mpr ⟨ok,rfl⟩
  simp only [ordinary,pkSize,pkRound,r,Option.some.injEq,true_and,
    accepts,ok,address]
  exact ⟨by rintro ⟨s,rfl,hs⟩; exact hs, fun h => ⟨_,rfl,h⟩⟩

def latest (past : Log) (x : Input) :=
  past.find? fun old => decide (address ctx old = x)

def answer (past : Log) (x : Input) (base : Seeds) : Seeds :=
  match latest ctx past x with
  | none => base
  | some old => old.sig.1

def viewed (past : Log) (base : Oracle) : Oracle := fun x => answer ctx past x (base x)

def collides (old e : Entry) :=
  old.frame ≠ e.frame ∧ ctx.digest old.frame = ctx.digest e.frame

def collision (past : Log) (e : Entry) : Prop :=
  ∃ old, latest ctx past (address ctx e) = some old ∧ collides ctx old e

def vector (past : Log) (e : Entry) : Vector :=
  match latest ctx past (address ctx e) with
  | none => fun _ => 0
  | some old => diff e.sig.2.1 old.sig.2.1

def valid (past : Log) := ∀ old ∈ past, allowed old.sig

theorem splitWin (past : Log) (base : Oracle) (e : Entry) (ok : valid past)
    (success : win ctx past (viewed ctx past base) e) :
    accepts ctx base e ∨ collision ctx past e ∨ shortRelation ctx.a (vector ctx past e) := by
  obtain ⟨⟨good,_,fresh⟩,seed⟩ := success
  unfold viewed answer at seed
  cases hx : latest ctx past (address ctx e) with
  | none => exact .inl ⟨good,by rw [hx] at seed; exact seed⟩
  | some old =>
    rw [hx] at seed
    have mem := List.mem_of_find?_eq_some hx
    unfold latest at hx
    have hit := List.find?_some hx
    have eq : address ctx old = address ctx e :=
      of_decide_eq_true hit
    by_cases same : old.frame = e.frame
    · have ne : e.sig ≠ old.sig := by
        intro he
        have h := List.append_cancel_left same
        have tag := (List.cons.inj h).1
        have packet : e.packet = old.packet := Prod.ext tag.symm (congrArg packSig he)
        exact fresh (List.mem_map.mpr ⟨old,mem,packet.symm⟩)
      refine .inr (.inr ?_)
      rw [vector,latest,hx]
      have pts := congrArg Prod.snd eq
      change publicPoint ctx.a ctx.pub (ctx.f old.sig.1) old.sig =
        publicPoint ctx.a ctx.pub (ctx.f e.sig.1) e.sig at pts
      change e.sig.1 = old.sig.1 at seed
      rw [seed] at pts
      exact binding _ _ _ _ _ good (ok _ mem) ne seed pts.symm
    · exact .inr (.inl ⟨old,hx,same,congrArg Prod.fst eq⟩)

#print axioms wireEvent
#print axioms ordinaryEvent
#print axioms splitWin
end
end LatticePost.Sign44.Security
