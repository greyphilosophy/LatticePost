import Client44

/-! Embed one challenge table in a byte-addressed source. Preserve the
    other inputs and the output tail at every changed address. No range
    test on the digest, expansion or signature bytes is assumed. -/
namespace LatticePost.Sign44.Security
open Stream (Byte Tape prepend first headBytes)
open Wire (Raw Source front)
noncomputable section
set_option exponentiation.threshold 40000

def unpackInput (bytes : List Byte) : Input :=
  let v := Wire.value (front 768 (bytes.drop 64))
  let d := Wire.emit 64 (by decide) 1024 v
  (front 64 bytes,fun j => Fin.ofNat 44 (d j).val)

theorem recoverInput (x : Input) : unpackInput (inputBytes x) = x := by
  have digits := Wire.packRound (padded x.2) (by decide) (w := 768) (by decide +kernel)
  simp only [unpackInput,inputBytes,Wire.octetListEq,Wire.afterPrefix,Wire.readPrefix,
    Wire.wholePrefix,digits]
  refine Prod.ext rfl (funext fun j => ?_)
  exact Fin.ext (Nat.mod_eq_of_lt (x.2 j).isLt)

theorem inputSize (x : Input) : (inputBytes x).length = 832 := by
  rw [inputBytes,Wire.octetListEq,List.length_append,List.length_ofFn,List.length_ofFn]

def key (raw : Raw) := unpackInput raw.2

/-- Route only the canonical six-bit encodings of digits below 44. -/
def active (raw : Raw) : Bool :=
  !raw.1 && decide (raw.2.length = 832) && decide (inputBytes (key raw) = raw.2)

theorem activeIff (raw : Raw) : active raw = true ↔ ∃ x, raw = (false,inputBytes x) := by
  constructor
  · intro h
    simp only [active,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
    exact ⟨key raw,Prod.ext h.1.1 h.2.symm⟩
  · rintro ⟨x,rfl⟩
    simp [active,key,recoverInput,inputSize]

def supply (src : Source) (h : Oracle) : Source := fun raw =>
  if active raw then prepend (h (key raw)) (fun j => src raw (32+j)) else src raw

theorem sameTail (src : Source) (h : Oracle) (raw : Raw) {n : Nat} (lo : 32 ≤ n) :
    supply src h raw n = src raw n := by
  rw [supply]
  split
  · rw [prepend,dif_neg (by omega),Nat.add_sub_of_le lo]
  · rfl

theorem tableAt (src : Source) (h : Oracle) : challengeHash (supply src h) = h := by
  funext x
  have hit := (activeIff (false,inputBytes x)).mpr ⟨x,rfl⟩
  simp only [challengeHash,supply,hit,if_true,key,recoverInput,headBytes]

theorem offDomain (src : Source) (h : Oracle) (raw : Raw) (different : raw.2.length ≠ 832) :
    supply src h raw = src raw := by
  simp only [supply,active,decide_eq_false different,Bool.and_false,Bool.false_and,
    Bool.false_eq_true,if_false]

theorem expansionAt (src : Source) (h : Oracle) : ball (supply src h) = ball src := by
  funext v
  have eq := offDomain src h (false,List.ofFn v) (by simp)
  simp only [ball,eq]

theorem digestAt (src : Source) (h : Oracle) (rho : Rho) (p : Public)
    (tag : Byte) (body : List Byte) (fit : ∃ i, body.length = Codec44.capacity i) :
    digestBytes (supply src h) (pkBytes rho p) (Recall44.frame tag body) =
    digestBytes src (pkBytes rho p) (Recall44.frame tag body) := by
  obtain ⟨i,len⟩ := fit
  have keyEq := offDomain src h (false,pkBytes rho p) (by simp [pkSize])
  have mu (tr : Digest) := offDomain src h
    (false,List.ofFn tr ++ [0,0] ++ Recall44.frame tag body) (by
      simp only [List.length_append,List.length_ofFn,List.length_cons,List.length_nil,
        Recall44.frame,Codec44.lengths.1,len]
      have := (Codec44.lengths.2 i).2.1
      omega)
  simp only [digestBytes,keyEq,mu]

theorem payloadAt (src : Source) (h : Oracle) (rho : Rho) (p : Public) (m : Payload) :
    digestBytes (supply src h) (pkBytes rho p) (framed m.idx m.msg) =
    digestBytes src (pkBytes rho p) (framed m.idx m.msg) :=
  digestAt _ _ _ _ _ _ ⟨m.idx,List.length_ofFn⟩

private theorem finishBind {A B : Type} {x : Option A} {f : A → Option B} {out : B}
    (ok : (x >>= f) = some out) : ∃ a, f a = some out := by
  cases x with
  | none => cases ok
  | some a => exact ⟨a,ok⟩

theorem decodedSize (e : Entry) (ok : decodes e) : ∃ i, e.body.length = Codec44.capacity i := by
  unfold decodes Recall44.decode at ok
  obtain ⟨_,step⟩ := finishBind ok
  obtain ⟨i,step⟩ := finishBind step
  obtain ⟨msg,out⟩ := finishBind step
  have eq : List.ofFn msg = e.body := Option.some.inj out
  exact ⟨i,by rw [← eq,List.length_ofFn]⟩

theorem verdictAt (src : Source) (h : Oracle) (a : Matrix) (rho : Rho) (p : Public)
    (f : Expand) (e : Entry) (valid : allowed e.sig) (ok : decodes e) :
    ordinary a (pkBytes rho p) (supply src h) f (e.frame,packSig e.sig) ↔
    accepts ⟨a,p,f,digestBytes src (pkBytes rho p)⟩ h e := by
  rw [ordinaryEvent _ _ _ _ _ _ valid,tableAt]
  simp only [accepts,address,Entry.frame,digestAt src h rho p e.tag e.body (decodedSize e ok)]

#print axioms recoverInput
#print axioms activeIff
#print axioms tableAt
#print axioms sameTail
#print axioms expansionAt
#print axioms digestAt
#print axioms decodedSize
#print axioms verdictAt
end
end LatticePost.Sign44.Security
