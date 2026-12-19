import KeyRows

/-! Exact acceptance and all three stored vectors for both builds, given
    the matrix from the public expansion and successful hash calls. -/
namespace LatticePost.Reference.CSource.Expansion
open Recovery (Buffer)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

section Mode44
variable (src : Wire.Source) (a : Sign44.Matrix)

def validate44 (b : B44) (digest : Seeded.Bytes 64) :=
  check b digest shortBad44 (recompute (matrix44 a) (pending44 b))

def install44 (raw pk : Buffer) : Option (Stored 4 4) :=
  if raw.length = 2560 ∧ pk.length = 1312 then
    let b := decode Key.mode44 raw pk
    if validate44 a b (Key.hashPK src pk) then some (store (pending44 b) b.low) else none
  else none

noncomputable def model44 (b : B44) :=
  let sk := secret44 b
  expected sk.s1 sk.s2 (Sign44.t0 (Sign44.relation a sk))

theorem validation44 (b : B44) :
    validate44 a b (Key.hashPK src (Key.pk b)) = true ↔ Key.checks src (Key.Import44.rel a) b :=
  checkEq b src (Key.Import44.rel a) _ _ short44 (recompute44 a b)

theorem stored44 (b : B44) (ok : Key.checks src (Key.Import44.rel a) b) :
    store (pending44 b) b.low = model44 a b := by
  rw [pending44Eq b ok.2.2.1]
  have range (r : Sign44.Row) (j : Transform.Index) :
      0 ≤ Sign44.relation a (secret44 b) r j ∧ Sign44.relation a (secret44 b) r j < 8380417 := by
    unfold Sign44.relation
    omega
  exact storeEq (secret44 b).s1 (secret44 b).s2 (Sign44.relation a (secret44 b))
    b.low b.high range ok.2.2.2

theorem install44Iff (raw pk : Buffer) (s : Stored 4 4) :
    install44 src a raw pk = some s ↔
      Key.accepted src (Key.Import44.rel a) raw pk ∧ s = model44 a (Key.read Key.mode44 raw pk) := by
  unfold install44
  split
  · rename_i h
    have len := (Key.sizes44 raw pk).mpr h
    have digest := congrArg (Key.hashPK src) (Key.packBlocks raw pk len).2
    rw [decodeEq fits44]
    dsimp only
    rw [← digest]
    split
    · rename_i valid
      have ok := (validation44 src a _).mp valid
      rw [stored44 src a _ ok,Option.some.injEq]
      exact ⟨fun e => ⟨⟨len,ok⟩,e.symm⟩,fun e => e.2.symm⟩
    · rename_i bad
      exact ⟨fun e => (nomatch e),fun e => (bad ((validation44 src a _).mpr e.1.2)).elim⟩
  · rename_i bad
    exact ⟨fun e => (nomatch e),fun e => (bad ((Key.sizes44 raw pk).mp e.1.1)).elim⟩

#print axioms install44Iff
end Mode44

section Mode65
variable (src : Wire.Source) (a : PointMass.Matrix)

def validate65 (b : B65) (digest : Seeded.Bytes 64) :=
  check b digest shortBad65 (recompute (matrix65 a) (pending65 b))

def install65 (raw pk : Buffer) : Option (Stored 5 6) :=
  if raw.length = 4032 ∧ pk.length = 1952 then
    let b := decode Key.mode65 raw pk
    if validate65 a b (Key.hashPK src pk) then some (store (pending65 b) b.low) else none
  else none

noncomputable def model65 (b : B65) :=
  let sk := secret65 b
  expected sk.s1 sk.s2 (ClassicalGame.t0 (ClassicalGame.relation a sk))

theorem validation65 (b : B65) :
    validate65 a b (Key.hashPK src (Key.pk b)) = true ↔ Key.checks src (Key.Import65.rel a) b :=
  checkEq b src (Key.Import65.rel a) _ _ short65 (recompute65 a b)

theorem stored65 (b : B65) (ok : Key.checks src (Key.Import65.rel a) b) :
    store (pending65 b) b.low = model65 a b := by
  rw [pending65Eq b ok.2.2.1]
  have range (r : Transform.Row) (j : Transform.Index) :
      0 ≤ ClassicalGame.relation a (secret65 b) r j ∧ ClassicalGame.relation a (secret65 b) r j < 8380417 := by
    unfold ClassicalGame.relation
    omega
  exact storeEq (secret65 b).s1 (secret65 b).s2 (ClassicalGame.relation a (secret65 b))
    b.low b.high range ok.2.2.2

theorem install65Iff (raw pk : Buffer) (s : Stored 5 6) :
    install65 src a raw pk = some s ↔
      Key.accepted src (Key.Import65.rel a) raw pk ∧ s = model65 a (Key.read Key.mode65 raw pk) := by
  unfold install65
  split
  · rename_i h
    have len := (Key.sizes65 raw pk).mpr h
    have digest := congrArg (Key.hashPK src) (Key.packBlocks raw pk len).2
    rw [decodeEq fits65]
    dsimp only
    rw [← digest]
    split
    · rename_i valid
      have ok := (validation65 src a _).mp valid
      rw [stored65 src a _ ok,Option.some.injEq]
      exact ⟨fun e => ⟨⟨len,ok⟩,e.symm⟩,fun e => e.2.symm⟩
    · rename_i bad
      exact ⟨fun e => (nomatch e),fun e => (bad ((validation65 src a _).mpr e.1.2)).elim⟩
  · rename_i bad
    exact ⟨fun e => (nomatch e),fun e => (bad ((Key.sizes65 raw pk).mp e.1.1)).elim⟩

#print axioms install65Iff
end Mode65

end LatticePost.Reference.CSource.Expansion
