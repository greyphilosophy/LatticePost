import KeyFields
import Byte44

/-! The two key lengths, exact offsets, and inverse block codec.
    The second 32-byte value in the secret input is opaque. -/
namespace LatticePost.Reference.Key
open Seeded (Bytes)
open PointMass (Tuple)
open Stream (Byte)
open Wire (front octetList readPrefix afterPrefix wholePrefix octetListEq)

structure Blocks (d : Layout) where
  rho : Bytes 32
  opaque32 : Bytes 32
  tr : Bytes 64
  small : Tuple d.n (2^d.w)
  low : Tuple d.m (2^13)
  publicSeed : Bytes 32
  high : Tuple d.m (2^10)

variable {d : Layout}

def raw (x : Blocks d) :=
  List.ofFn x.rho ++ (List.ofFn x.opaque32 ++ (List.ofFn x.tr ++
    (octetList d.shorts x.small ++ octetList d.lows x.low)))

def pk (x : Blocks d) := List.ofFn x.publicSeed ++ octetList d.tops x.high

def lengths (d : Layout) (sk pub : List Byte) :=
  sk.length = 128+d.shorts+d.lows ∧ pub.length = 32+d.tops

theorem sizes (x : Blocks d) : lengths d (raw x) (pk x) := by
  simp only [lengths,raw,pk,octetListEq,List.length_append,List.length_ofFn]
  exact ⟨by omega,True.intro⟩

def read (d : Layout) (sk pub : List Byte) : Blocks d :=
  let at32 := sk.drop 32
  let at64 := at32.drop 32
  let at128 := at64.drop 64
  { rho := front 32 sk
    opaque32 := front 32 at32
    tr := front 64 at64
    small := fields d.w d.n (front d.shorts at128)
    low := fields 13 d.m (front d.lows (at128.drop d.shorts))
    publicSeed := front 32 pub
    high := fields 10 d.m (front d.tops (pub.drop 32)) }

theorem readBlocks (x : Blocks d) : read d (raw x) (pk x) = x := by
  simp only [read,raw,pk,octetListEq,readPrefix,afterPrefix,wholePrefix,
    unpack d.width d.shortSize,unpack (by unfold Bits.supported; decide) d.lowSize,
    unpack (by unfold Bits.supported; decide) d.topSize]

theorem packBlocks (sk pub : List Byte) (ok : lengths d sk pub) :
    raw (read d sk pub) = sk ∧ pk (read d sk pub) = pub := by
  obtain ⟨sr,sp⟩ := ok
  have a : 32 ≤ sk.length := by omega
  have b : 32 ≤ (sk.drop 32).length := by simp only [List.length_drop]; omega
  have c : 64 ≤ ((sk.drop 32).drop 32).length := by simp only [List.length_drop]; omega
  have e : d.shorts ≤ (((sk.drop 32).drop 32).drop 64).length := by
    simp only [List.length_drop]; omega
  have f : ((((sk.drop 32).drop 32).drop 64).drop d.shorts).length = d.lows := by
    simp only [List.length_drop]; omega
  have g : 32 ≤ pub.length := by omega
  have k : (pub.drop 32).length = d.tops := by simp only [List.length_drop]; omega
  simp only [read,raw,pk,octetListEq,repack d.width d.shortSize,
    repack (by unfold Bits.supported; decide) d.lowSize,
    repack (by unfold Bits.supported; decide) d.topSize,
    last _ f,last _ k,split _ e,split _ c,split _ b,split _ a,split _ g,and_self]

theorem sizes44 (sk pub : List Byte) :
    lengths mode44 sk pub ↔ sk.length = 2560 ∧ pub.length = 1312 := Iff.rfl
theorem sizes65 (sk pub : List Byte) :
    lengths mode65 sk pub ↔ sk.length = 4032 ∧ pub.length = 1952 := Iff.rfl

#print axioms readBlocks
#print axioms packBlocks
end LatticePost.Reference.Key
