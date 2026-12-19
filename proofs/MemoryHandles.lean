import MemoryInstall

/-! The caller's public output and the public key used by the typed
    signer come from the same successful constructor. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (Mode layout Buffer)
open Seeded (Bytes)
open Lifetime (Handle Input Provider)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {n l k : Nat}

def install (m : Mode) (p : Addr) (a : Image) (h : Handle (Data n l k)) :=
  storeKey m p a h.state h.pk h.left

theorem constructor {m : Mode} {x : Input} {e : Provider} {pk : Buffer}
    {hashes : Bool} {load : Option (Data n l k)} {h : Handle (Data n l k)}
    (shape : Shape m n l k) (size : pk.length = (layout m).publicBytes)
    (ok : (Lifetime.construct m x e pk hashes load).handle = some h)
    (p : Addr) (a : Image) :
    let b := install m p a h
    (Lifetime.construct m x e pk hashes load).out = some (firstBytes m p b) ∧
    firstBytes m p b = h.pk ∧ allowance m p b = x.budget ∧
    state m p b n l k = h.state := by
  obtain ⟨_,_,_,pub,_⟩ := (Lifetime.returned ..).mp ok
  obtain ⟨out,left,_⟩ := Lifetime.success _ _ _ _ _ _ _ ok
  obtain ⟨key,budget,data⟩ := readback p a h.state h.pk h.left shape (by rwa [pub])
  exact ⟨out.trans (congrArg some key.symm),key,budget.trans left,data⟩

theorem publishKey {m : Mode} {p dst : Addr} {t : Alloc} {b : Image} {after : Chunk}
    (copy : Copy t b.u8 after dst (atField m p .key_pk) (layout m).publicBytes) :
    read after dst (layout m).publicBytes = firstBytes m p b ∧
    read after (atField m p .key_pk) (layout m).publicBytes = firstBytes m p b :=
  ⟨copy.output,copy.frame.preserve (flip copy.separate)⟩

theorem ready44 (x : Input) (e : Provider) (src : Wire.Source) (raw pk : Buffer)
    (hashes : Bool) (h : Handle Expansion.State44)
    (ok : (Lifetime.create44 x e src raw pk hashes).handle = some h)
    (p : Addr) (a : Image) (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) :
    let b := install .small p a h
    let s := state .small p b 4096 4 4
    let key := firstBytes .small p b
    Caller.Correct .small i msg key (Expansion.run44 src s i msg)
      (fun sig => ∀ j, 248 ≤ j → Sign44.strictOrdinary s.a key src j (Sign44.framed i msg,sig)) := by
  obtain ⟨_,_,setup,_,_⟩ := (Lifetime.returned ..).mp ok
  have size := ((Key.sizes44 raw pk).mp ((Expansion.setup44Iff ..).mp setup).2.1.1).2
  obtain ⟨_,pub,_,data⟩ := constructor builds.1 size ok p a
  dsimp only
  rw [pub,data]
  exact Lifetime.installed44 x e src raw pk hashes h ok i msg

theorem ready65 (x : Input) (e : Provider) (src : Wire.Source) (raw pk : Buffer)
    (hashes : Bool) (h : Handle Expansion.State65)
    (ok : (Lifetime.create65 x e src raw pk hashes).handle = some h)
    (p : Addr) (a : Image) (msg : Wire.Payload) :
    let b := install .large p a h
    let s := state .large p b 7680 5 6
    let key := firstBytes .large p b
    Caller.Correct .large msg.idx msg.data key (Expansion.run65 src s msg)
      (fun sig => ∀ j, 248 ≤ j → Reference.Mode65.strictOrdinary s.a key (Key.Import65.topBytes key)
        src j (Wire.framed msg) sig) := by
  obtain ⟨_,_,setup,_,_⟩ := (Lifetime.returned ..).mp ok
  have size := ((Key.sizes65 raw pk).mp ((Expansion.setup65Iff ..).mp setup).2.1.1).2
  obtain ⟨_,pub,_,data⟩ := constructor builds.2 size ok p a
  dsimp only
  rw [pub,data]
  exact Lifetime.installed65 x e src raw pk hashes h ok msg

#print axioms constructor
#print axioms publishKey
#print axioms ready44
#print axioms ready65
end LatticePost.Reference.CSource.Typed
