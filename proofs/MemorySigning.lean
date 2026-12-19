import MemoryHandles
import MemoryPublish

/-! Visible postconditions for signing. In addition to ordinary controller
    agreement on status and the ghost charge count, require the memory at
    the final recovery call to match that attempt. No whole-heap frame is
    presumed for lp_sign. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (Mode layout Buffer capacity zeros)
open Caller (Receipt Trial Draw)
open Seeded (Bytes)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def counter (m : Mode) (p : Addr) (a : Image) :=
  a.u64 (atIndex m p .key_left 0)

structure Accounting (m : Mode) (p : Addr) (a b : Image) (r : Receipt) : Prop where
  entry : is_uint64 (counter m p a)
  exit : is_uint64 (counter m p b)
  disable : r.status = -2 → counter m p b = 0
  spent : r.status ≠ -2 → counter m p b + r.used = counter m p a
  publicBytes : ∀ j : Fin (layout m).publicBytes,
    b.u8 (atIndex m p .key_pk j.val) = a.u8 (atIndex m p .key_pk j.val)

theorem account {m : Mode} {p : Addr} {a b : Image} (x : Caller.Input)
    (events : Nat → Signer.Event Buffer) (start cap : Nat)
    (post : Accounting m p a b (Caller.execute m x events start (allowance m p a) cap)) :
    let r := Caller.execute m x events start (allowance m p a) cap
    allowance m p b = r.left ∧ firstBytes m p b = firstBytes m p a ∧
    r.used ≤ cap ∧ allowance m p b + r.used ≤ allowance m p a := by
  have pk : firstBytes m p b = firstBytes m p a := by
    unfold firstBytes read
    congr 1
    funext j
    exact congrArg (fun x : Int => Fin.ofNat 256 x.toNat) (post.publicBytes j)
  rw [Caller.refinement] at post ⊢
  let left := allowance m p a
  let result := Signer.call (Caller.valid m x) (Caller.prepared x) events start left cap
  have budget := Signer.budget (Caller.valid m x) (Caller.prepared x) events start left cap
  have eq : allowance m p b = Signer.after left result := by
    have entry : left = (counter m p a).toNat := rfl
    change (counter m p b).toNat = _
    have h := post.spent
    have f := post.disable
    have lo := post.entry.1
    have hi := post.exit.1
    change Caller.code result.status ≠ -2 → counter m p b + result.used = counter m p a at h
    change Caller.code result.status = -2 → counter m p b = 0 at f
    unfold Signer.after
    cases st : result.status <;> simp [st,Caller.code] at h f ⊢ <;> omega
  exact ⟨eq,pk,budget.1,by rw [eq]; exact budget.2.1⟩

variable {n : Nat} {m : Mode} {i : Wire.ProfileId}
variable {msg : Bytes (capacity m i)} {pk : Buffer} {f : Trial n} {judge : Buffer → Prop}

/-- On success the last charged attempt supplies the source bytes. The
    controller's output buffer does not appear in this premise. -/
structure Exit (m : Mode) (f : Trial n) (xs : Nat → Draw n) (start : Nat)
    (r : Receipt) (t : Alloc) (w dst : Addr) (b : Chunk) : Prop where
  failure : r.status ≠ 1 → ∀ j : Fin (layout m).signatureBytes, b (shift dst j.val) = 0
  success : r.status = 1 →
    ∃ snapshot copied : Chunk,
      f (xs (start+(r.used-1))).bytes =
        some (true,read snapshot (atField m w .work_sig) (layout m).signatureBytes) ∧
      Copy t snapshot copied dst (atField m w .work_sig) (layout m).signatureBytes ∧
      (∀ j : Fin (layout m).signatureBytes, b (shift dst j.val) = copied (shift dst j.val))

theorem signature (h : Caller.Correct m i msg pk f judge) (xs : Nat → Draw n)
    (alloc hash : Bool) (start left cap : Nat) {t : Alloc} {w dst : Addr} {b : Chunk}
    (post : Exit m f xs start (Caller.sign m i msg pk f xs alloc hash start left cap) t w dst b) :
    let r := Caller.sign m i msg pk f xs alloc hash start left cap
    let sig := read b dst (layout m).signatureBytes
    r.output = some sig ∧
    (r.status = 1 → Caller.Origin m i msg pk f xs start left cap r sig ∧
      Recovery.Guarantee m i pk sig msg ∧ judge sig) ∧
    (r.status ≠ 1 → sig = zeros (layout m).signatureBytes) := by
  let r := Caller.sign m i msg pk f xs alloc hash start left cap
  by_cases ok : r.status = 1
  · obtain ⟨_,_,sig,out,origin,good,strict⟩ :=
      Caller.release h xs alloc hash start left cap ok
    obtain ⟨snapshot,copied,hit,cp,stable⟩ := post.success ok
    have source : read snapshot (atField m w .work_sig) (layout m).signatureBytes = sig := by
      obtain ⟨k,_,used,_,_,_,trial,_⟩ := origin
      rw [used,Nat.add_sub_cancel] at hit
      rw [trial] at hit
      exact (Prod.mk.inj (Option.some.inj hit)).2.symm
    have dest : read b dst (layout m).signatureBytes = sig := by
      rw [← source,← cp.output]
      unfold read
      congr 1
      funext j
      exact congrArg (fun x : Int => Fin.ofNat 256 x.toNat) (stable j)
    dsimp only
    rw [dest]
    exact ⟨out,fun _ => ⟨origin,good,strict⟩,fun no => (no ok).elim⟩
  · have zero : read b dst (layout m).signatureBytes = zeros (layout m).signatureBytes := by
      have eq : view b dst (layout m).signatureBytes = fun _ => 0 := by
        funext j
        simp only [view,line,byte,post.failure ok j]
        rfl
      rw [read,eq,zeros]
      apply List.ext_getElem <;> simp
    refine ⟨?_,fun yes => (ok yes).elim,fun _ => zero⟩
    unfold r at ok
    rw [zero,Caller.signEq]
    rw [Caller.signEq] at ok
    generalize Signer.call _ _ _ _ _ _ = z at ok ⊢
    obtain ⟨used,status⟩ := z
    cases status <;> simp [Caller.observe,Caller.code,Signer.output] at ok ⊢

#print axioms account
#print axioms signature
end LatticePost.Reference.CSource.Typed
