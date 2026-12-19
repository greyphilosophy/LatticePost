import KeyInstall
import KeyMatrix

/-! The supplied public seed determines the matrix. A successful import
    installs its digest and its three transformed polynomial vectors.
    The shared root table is the constant proved in PolyRoots. -/
namespace LatticePost.Reference.CSource.Expansion
open Seeded (Bytes)
open Recovery (Buffer)
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

structure State (α : Type) (l k : Nat) where
  a : α
  tr : Bytes 64
  vectors : Stored l k

def build {α : Type} {l k : Nat} (matrix : Option α) (digest : Bytes 64)
    (load : α → Option (Stored l k)) :=
  matrix.bind fun a => (load a).map fun v => State.mk a digest v

theorem buildIff {α : Type} {l k : Nat} (matrix : Option α) (digest : Bytes 64)
    (load : α → Option (Stored l k)) (s : State α l k) :
    build matrix digest load = some s ↔
    matrix = some s.a ∧ load s.a = some s.vectors ∧ s.tr = digest := by
  constructor
  · intro h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ha,hv,rfl⟩
  · rintro ⟨ha,hv,ht⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,ha,Option.map_eq_some_iff.mpr
      ⟨_,hv,by rw [← ht]⟩⟩

abbrev State44 := State Sign44.Matrix 4 4

def setup44 (src : Wire.Source) (raw pk : Buffer) : Option State44 :=
  if raw.length ≠ 2560 ∨ pk.length ≠ 1312 then none
  else build (expand 16 4 src (Wire.front 32 pk)) (Key.hashPK src pk)
    (fun a => install44 src a raw pk)

theorem setup44Iff (src : Wire.Source) (raw pk : Buffer) (s : State44) :
    setup44 src raw pk = some s ↔
      Setup.matrix 16 4 src (Wire.front 32 pk) = some s.a ∧
      Key.accepted src (Key.Import44.rel s.a) raw pk ∧
      s.tr = Key.hashPK src pk ∧ s.vectors = model44 s.a (Key.read Key.mode44 raw pk) := by
  unfold setup44
  split
  · rename_i bad
    refine ⟨fun h => (nomatch h),fun h => ?_⟩
    have len := (Key.sizes44 raw pk).mp h.2.1.1
    exact (bad.elim (fun e => e len.1) (fun e => e len.2)).elim
  rw [buildIff,expandEq]
  rw [install44Iff]
  apply and_congr_right
  intro _
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

abbrev State65 := State PointMass.Matrix 5 6

def setup65 (src : Wire.Source) (raw pk : Buffer) : Option State65 :=
  if raw.length ≠ 4032 ∨ pk.length ≠ 1952 then none
  else build (expand 30 5 src (Wire.front 32 pk)) (Key.hashPK src pk)
    (fun a => install65 src a raw pk)

theorem setup65Iff (src : Wire.Source) (raw pk : Buffer) (s : State65) :
    setup65 src raw pk = some s ↔
      Setup.matrix 30 5 src (Wire.front 32 pk) = some s.a ∧
      Key.accepted src (Key.Import65.rel s.a) raw pk ∧
      s.tr = Key.hashPK src pk ∧ s.vectors = model65 s.a (Key.read Key.mode65 raw pk) := by
  unfold setup65
  split
  · rename_i bad
    refine ⟨fun h => (nomatch h),fun h => ?_⟩
    have len := (Key.sizes65 raw pk).mp h.2.1.1
    exact (bad.elim (fun e => e len.1) (fun e => e len.2)).elim
  rw [buildIff,expandEq]
  rw [install65Iff]
  apply and_congr_right
  intro _
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

#print axioms setup44Iff
#print axioms setup65Iff
end LatticePost.Reference.CSource.Expansion
