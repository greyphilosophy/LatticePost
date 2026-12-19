import RefineProvider

/-! Initial clear, guards and the complete non-null call. Inputs need
    their full extents only on paths that pass the argument guards. -/
namespace LatticePost.Reference.CSource.Refine
open Typed Recovery
open Stream (Byte)
open Wire (ProfileId)
set_option maxHeartbeats 1600000

variable {t : Alloc} {a u : Chunk} {m : Mode} {h : Sites} {n : Nat}

structure Inputs (t : Alloc) (a : Chunk) (m : Mode) (h : Sites) (n : Nat)
    (pk xs : Buffer) : Prop extends Ready t m h n where
  pkApart : separated h.key (layout m).publicBytes h.dst n
  sigApart : separated h.sig (layout m).signatureBytes h.dst n
  labApart : separated h.lab (layout m).label.length h.dst n
  pkData : read a h.key (layout m).publicBytes = pk
  sigData : read a h.sig (layout m).signatureBytes = xs
  labData : read a h.lab (layout m).label.length = (layout m).label

theorem candidateSafe (e : Provider) (i : ProfileId) (pk sig : Buffer)
    (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (w : Inputs t a m h (capacity m i) pk sig) :
    let n := capacity m i
    let r := Recovery.candidate m i e pk sig
    let ops := .fill h.dst n :: lookup m (Wire.code i) :: (prepare m i h sig ++ tailOps m h n r)
    Safe t u a ops ∧
      Frame (write a h.dst (r.output.getD [])) (replay u a ops) h.st (total m) := by
  let n := capacity m i
  let r := Recovery.candidate m i e pk sig
  let start := write a h.dst (zeros n)
  let init := prepare m i h sig
  let cur := replay u start init
  have cleared := clearBytes w.dst a
  have startTyped : is_uint8_chunk start := writeTyped typed _ _
  have label := (cleared.frame.preserve w.labApart).trans w.labData
  have key := (cleared.frame.preserve w.pkApart).trans w.pkData
  have src := (cleared.frame.preserve w.sigApart).trans w.sigData
  have ready := prepareSafe i startTyped clean w.toWorkspace label
  rw [src] at ready
  obtain ⟨safe,fr,input⟩ := ready
  have zero : read cur h.dst n = zeros n := (fr.preserve (flip w.dstSep)).trans cleared.output
  obtain ⟨ok,post⟩ := finishSafe u e i pk sig (replayTyped clean startTyped init) w.toReady
    zero ((fr.preserve (flip w.keySep)).trans key) ((fr.preserve (flip w.sigSep)).trans src) input
  have len : (r.output.getD []).length = n := by
    unfold r Recovery.candidate
    dsimp only
    split
    · simp [zeros,n]
    · simp only [Recovery.verify]
      split <;> (repeat' first | split | solve | simp [zeros,n])
  have copied := writeFrame start h.dst (r.output.getD [])
  rw [len] at copied
  have final := transFrame cleared.frame copied
  have overwrite : write start h.dst (r.output.getD []) = write a h.dst (r.output.getD []) := by
    have hh := unique (writeTyped startTyped _ _) final
    unfold n at len
    rwa [← len,readWrite] at hh
  refine ⟨⟨w.dst,lookupAllowed _ _ _ _,safeAppend.mpr ⟨safe,ok⟩⟩,?_⟩
  change Frame (write a h.dst (r.output.getD []))
    (replay u start (init ++ tailOps m h n r)) h.st (total m)
  rw [replayAppend,← overwrite]
  exact transFrame (writeBoth _ fr) post

def Allowed (t : Alloc) (a : Chunk) (m : Mode) (h : Sites) (pk xs : Option Buffer)
    (len : Nat) :=
  ∀ key sig, pk = some key → xs = some sig →
    key.length = (layout m).publicBytes → sig.length = (layout m).signatureBytes →
    Inputs t a m h len key sig

theorem entrySafe (e : Provider) (tag : Byte) (pk xs : Option Buffer)
    (typed : is_uint8_chunk a) (clean : is_uint8_chunk u) (live : valid_rw t h.dst n)
    (allow : Allowed t a m h pk xs n) :
    let ops := .fill h.dst n :: entry m e h tag pk xs n
    let r := Recovery.recover m e tag pk xs true n
    Safe t u a ops ∧
      Frame (write a h.dst (r.output.getD [])) (replay u a ops) h.st (total m) := by
  have earlyStop : Safe t u a [.fill h.dst n] ∧
      Frame (write a h.dst (zeros n)) (write a h.dst (zeros n)) h.st (total m) :=
    ⟨⟨live,trivial⟩,reflFrame _ _ _⟩
  cases pk with
  | none => exact earlyStop
  | some key =>
    cases xs with
    | none => exact earlyStop
    | some sig =>
      have checked : Safe t u a [.fill h.dst n,lookup m tag] ∧
          Frame (write a h.dst (zeros n)) (write a h.dst (zeros n)) h.st (total m) :=
        ⟨⟨live,lookupAllowed _ _ _ _,trivial⟩,reflFrame _ _ _⟩
      by_cases bad : key.length ≠ (layout m).publicBytes ∨
          sig.length ≠ (layout m).signatureBytes ∨ n = 0
      · have skip : key.length ≠ (layout m).publicBytes ∨
            sig.length ≠ (layout m).signatureBytes ∨ n = 0 ∨ n ≠ size m tag.val := by omega
        simp only [entry,Recovery.recover,if_true,bad,skip]
        exact earlyStop
      have kl : key.length = (layout m).publicBytes := by omega
      have sl : sig.length = (layout m).signatureBytes := by omega
      have nz : n ≠ 0 := by omega
      simp only [entry,Recovery.recover,if_true,kl,sl,nz,ne_eq,not_true_eq_false,
        false_or,if_false]
      by_cases eq : n = size m tag.val
      · rw [if_neg (show ¬ n ≠ size m tag.val from fun bad => bad eq),if_neg (show ¬ n ≠ size m tag.val from fun bad => bad eq)]
        have args := allow key sig rfl rfl kl sl
        cases hp : Wire.profile tag with
        | none => exact checked
        | some i =>
          rw [table,hp] at eq
          change n = capacity m i at eq
          subst n
          have ht := (Wire.profileOnly _ _).mp hp
          subst tag
          exact candidateSafe e i key sig typed clean args
      · rw [if_pos eq,if_pos eq]
        exact checked

#print axioms candidateSafe
#print axioms entrySafe
end LatticePost.Reference.CSource.Refine
