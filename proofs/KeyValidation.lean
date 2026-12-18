import KeyRound

/-! A block-by-block specification of successful expanded-key import
    conditional on the supplied matrix and XOF. The 32 bytes between
    rho and tr are preserved by the codec and unused by validation. -/
namespace LatticePost.Reference.Key
open Seeded (Bytes)
open Stream (Byte)
open Wire (Source)

variable {d : Layout}

def hashPK (src : Source) (pub : List Byte) := Stream.first 64 (src (false,pub))
def publicBytes (rho : Bytes 32) (t : Column d) :=
  List.ofFn rho ++ Wire.octetList d.tops (fun i => top (t i))

def make (src : Source) (rel : Relation d) (rho extra : Bytes 32) (x : Small d) : Blocks d :=
  ⟨rho,extra,hashPK src (publicBytes rho (rel x)),stored x,
    fun i => bottom (rel x i),rho,fun i => top (rel x i)⟩

def checks (src : Source) (rel : Relation d) (b : Blocks d) :=
  b.rho = b.publicSeed ∧ b.tr = hashPK src (pk b) ∧
  (∀ i, (b.small i).val ≤ 2*d.eta) ∧
  ∀ j, parts (rel (extract b.small) j) (b.high j) (b.low j)

theorem made (src : Source) (rel : Relation d) (rho extra : Bytes 32) (x : Small d) :
    checks src rel (make src rel rho extra x) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · exact fun i => Nat.sub_le _ _
  · intro j
    simp only [make,extractStored,partsIff,and_self]

theorem unique (src : Source) (rel : Relation d) (b : Blocks d)
    (ok : checks src rel b) :
    b = make src rel b.publicSeed b.opaque32 (extract b.small) := by
  obtain ⟨seed,tr,valid,split⟩ := ok
  have h : b.high = fun i => top (rel (extract b.small) i) :=
    funext fun i => ((partsIff _ _ _).mp (split i)).1
  have l : b.low = fun i => bottom (rel (extract b.small) i) :=
    funext fun i => ((partsIff _ _ _).mp (split i)).2
  rw [pk,h] at tr
  unfold make
  rw [← l,← h,(storedExtract _).mpr valid]
  have tr' : b.tr = hashPK src (publicBytes b.publicSeed (rel (extract b.small))) := tr
  rw [← tr']
  exact congrArg (fun r => Blocks.mk r b.opaque32 b.tr b.small b.low b.publicSeed b.high) seed

def accepted (src : Source) (rel : Relation d) (sk pub : List Byte) :=
  lengths d sk pub ∧ checks src rel (read d sk pub)

theorem acceptedIff (src : Source) (rel : Relation d) (sk pub : List Byte) :
    accepted src rel sk pub ↔ ∃ rho extra x,
      sk = raw (make src rel rho extra x) ∧ pub = publicBytes rho (rel x) := by
  constructor
  · rintro ⟨ok,test⟩
    have round := packBlocks _ _ ok
    have eq := unique src rel _ test
    rw [eq] at round
    exact ⟨_,_,_,round.1.symm,round.2.symm⟩
  · rintro ⟨rho,extra,x,rfl,rfl⟩
    let b := make src rel rho extra x
    change lengths d (raw b) (pk b) ∧ checks src rel (read d (raw b) (pk b))
    rw [readBlocks]
    exact ⟨sizes b,made _ _ _ _ _⟩

def witness (d : Layout) (sk pub : List Byte) : Small d :=
  extract (read d sk pub).small

theorem installed (src : Source) (rel : Relation d) (sk pub : List Byte)
    (ok : accepted src rel sk pub) :
    pub = publicBytes (Wire.front 32 pub) (rel (witness d sk pub)) ∧
    (read d sk pub).tr = hashPK src pub ∧
    (∀ i, ((witness d sk pub i).val : Int) - d.eta =
      (d.eta : Int) - ((read d sk pub).small i).val) ∧
    (∀ j, parts (rel (witness d sk pub) j) ((read d sk pub).high j)
      ((read d sk pub).low j)) := by
  have hp := (packBlocks sk pub ok.1).2
  obtain ⟨_,tr,valid,parts⟩ := ok.2
  refine ⟨?_,tr.trans (congrArg (hashPK src) hp),centered (d := d) _ valid,parts⟩
  have h : (read d sk pub).high = fun i => top (rel (witness d sk pub) i) :=
    funext fun i => ((partsIff _ _ _).mp (parts i)).1
  rw [pk,h] at hp
  exact hp.symm

#print axioms installed

#print axioms made
#print axioms unique
#print axioms acceptedIff
end LatticePost.Reference.Key
