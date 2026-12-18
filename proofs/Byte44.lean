import Verify44

/-! Successful finite-buffer signing verifies on the reconstructed byte frame.
    One fixed source supplies all hash prefixes. Key generation and expansion
    of the public matrix from rho are parameters of this correctness result. -/
namespace LatticePost.Sign44
open PointMass
open Stream (Byte first)
open Seeded (Bytes)
open Wire (octetList octets front Source)
noncomputable section
set_option exponentiation.threshold 42000

abbrev Rho := Bytes 32
def pkBytes (rho : Rho) (pub : Public) := List.ofFn rho ++ octetList 1280 pub

def readPK (xs : List Byte) : Rho × Public :=
  (front 32 xs, Wire.emit 1024 (by decide) 1024 (Wire.value (front 1280 (xs.drop 32))))

theorem pkRound (rho : Rho) (pub : Public) : readPK (pkBytes rho pub) = (rho,pub) := by
  have key := Wire.packRound pub (by decide) (w := 1280) (by decide +kernel)
  simp only [readPK,pkBytes,Wire.octetListEq,Wire.readPrefix,Wire.afterPrefix,
    Wire.wholePrefix,key]

theorem pkSize (rho : Rho) (pub : Public) : (pkBytes rho pub).length = 1312 := by
  rw [pkBytes,Wire.octetListEq,List.length_append,List.length_ofFn,List.length_ofFn]

def digestBytes (src : Source) (pk msg : List Byte) : Digest :=
  let tr := first 64 (src (false,pk))
  first 64 (src (false,List.ofFn tr ++ [0,0] ++ msg))

/-- Each high digit occupies six bits, even though the digit is below 44. -/
def padded (d : Digits) : Tuple 1024 64 := fun i => ⟨(d i).val,by omega⟩
def inputBytes (x : Input) := List.ofFn x.1 ++ octetList 768 (padded x.2)
def challengeHash (src : Source) : Oracle :=
  fun x => first 32 (src (false,inputBytes x))

theorem inputInjective (x y : Input) (e : inputBytes x = inputBytes y) : x = y := by
  have pre := congrArg (front 64) e
  have tail := congrArg (fun xs => (List.drop 64 xs)) e
  simp only [inputBytes,Wire.readPrefix] at pre
  simp only [inputBytes,Wire.afterPrefix,Wire.octetListEq] at tail
  have same := congrArg (fun xs => Wire.emit 64 (by decide) 1024
    (Wire.value (front 768 xs))) tail
  simp only [Wire.wholePrefix,Wire.packRound _ _ (by decide +kernel : 64^1024 ≤ 256^768)] at same
  exact Prod.ext pre (funext fun i => Fin.ext (congrArg (Fin.val (n := 64)) (congrFun same i)))

def ball (src : Source) : Expansion := fun v =>
  let tape := src (false,List.ofFn v)
  expand (first 8 tape) (fun i => tape (8 + i.val))

/-- Verification takes an explicit message and does not use the payload codec.
    If expansion overflows, any completion outside the finite prefix suffices
    for correctness on a released signature. -/
def ordinary (a : Matrix) (pk : List Byte) (src : Source) (f : Expand)
    (pair : Recall44.Ordinary) : Prop :=
  pk.length = 1312 ∧ ∃ s, parseSig pair.2 = some s ∧
    s.1 = challengeHash src (digestBytes src pk pair.1,
      publicPoint a (readPK pk).2 (f s.1) s)

def framed (i : Profile) (msg : Bytes (Codec44.capacity i)) :=
  Recall44.frame (Wire.code i) (List.ofFn msg)

def byteRequest (src : Source) (pk : List Byte) (i : Profile) (msg : Bytes (Codec44.capacity i)) :
    Msg := ⟨i,lower i msg,digestBytes src pk (framed i msg)⟩

theorem released {a : Matrix} {sk : Secrets} {g : Expansion} {m : Msg} {h : Oracle}
    {x : RandomMask} {s : Signature} (ok : run a sk g m h x = some (some s)) :
    ∃ z : Mask (source m.idx), let v := h (m.mu,encode (image a (draw m.lo z)))
      (g v).isSome ∧ check a sk (extend g) m.lo z v = some s := by
  unfold run at ok
  cases hz : sampleWords m.idx x with
  | none => simp [hz] at ok
  | some z =>
    refine ⟨z,?_⟩
    simp only [hz,Option.bind_some,report] at ok
    split at ok
    · exact ⟨by assumption,Option.some.inj ok⟩
    · contradiction

/-- All 33 profiles, any fixed hash source and any 1,069-word tape.
    f may finish a challenge using a longer stream in the verifier. -/
theorem honestByteJudge (a : Matrix) (sk : Secrets) (rho : Rho) (src : Source) (f : Expand)
    (agrees : ∀ v c, ball src v = some c → f v = c)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (x : RandomMask) (s : Signature)
    (ok : run a sk (ball src) (byteRequest src (pkBytes rho (compress (relation a sk))) i msg)
      (challengeHash src) x = some (some s)) :
    (packSig s).length = 2420 ∧
    Recall44.convert (Wire.code i, packSig s) = some (framed i msg, packSig s) ∧
    ordinary a (pkBytes rho (compress (relation a sk))) src f (framed i msg,packSig s) := by
  let pk := pkBytes rho (compress (relation a sk))
  let mu := digestBytes src pk (framed i msg)
  obtain ⟨z,full,accept⟩ := released ok
  let v := challengeHash src (mu,encode (image a (draw (lower i msg) z)))
  have passed : check a sk (extend (ball src)) (lower i msg) z v = some s := accept
  have fitted := acceptedAllowed passed
  have decoded := packetRound a sk _ i msg z v s passed
  have pt := honestPoint a sk _ _ z v s passed
  have exp : f v = extend (ball src) v := by
    change (ball src v).isSome at full
    cases hv : ball src v with
    | none => simp [hv] at full
    | some c => simp [extend,hv,agrees v c hv]
  refine ⟨sigSize s fitted,?_,pkSize _ _,s,(parseSigIff _ _).mpr ⟨fitted,rfl⟩,?_⟩
  · rw [Recall44.convert,decoded]; rfl
  · dsimp only
    rw [pkRound,pt.1,exp,pt.2]

#print axioms pkRound
#print axioms inputInjective
#print axioms honestByteJudge
end
end LatticePost.Sign44
