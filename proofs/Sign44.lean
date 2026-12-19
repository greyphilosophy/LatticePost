import Codec44

/-! ML-DSA-44 arithmetic in the expanded matrix model. The NTT and signed
monomial identities are shared with Residual. Here both vectors have four
polynomials and each challenge contains 39 signed terms. -/

namespace LatticePost.Sign44
open PointMass
open Transform (F Index Poly transform inverse forwardInverse transformSub injective residue)
open ClassicalGame (Signed Term action spectrum factor liftPoly actionSpec addSpec subSpec
  residueAdd roll turn)
open scoped Lean.Grind
noncomputable section

abbrev Matrix := Tuple 4096 8380417
abbrev Mask (w : Nat) := Tuple 1024 w
abbrev Image := Vec 1024
abbrev Column := Fin 4
abbrev Row := Fin 4
abbrev Seeds := Tuple 32 256
abbrev Digest := Tuple 64 256
abbrev Digits := Tuple 1024 44
abbrev Input := Digest × Digits
abbrev Oracle := ClassicalGame.Table Input Seeds
abbrev Challenge := {ts : List Term // ts.length = 39}
abbrev Expand := Seeds → Challenge

variable {w : Nat}
def maskIndex (c : Column) (i : Index) : Fin 1024 :=
  ⟨256*c.val + i.val, by omega⟩

def maskPoly (x : Mask w) (c : Column) : Poly :=
  fun i => ⟨(x (maskIndex c i)).val % 8380417, Nat.mod_lt _ (by decide)⟩

def sample (x : Mask w) (c : Column) (j : Index) : F := transform (maskPoly x c) j

def entry (r : Row) (c : Column) (j : Index) : Fin 4096 :=
  ⟨1024*r.val + 256*c.val + j.val, by omega⟩

def output (r : Row) (i : Index) : Fin 1024 :=
  ⟨256*r.val + i.val, by omega⟩

theorem matrixExt {a b : Matrix}
    (h : ∀ r c j, a (entry r c j) = b (entry r c j)) : a = b := by
  funext k
  let r : Row := ⟨k.val/1024,by omega⟩
  let c : Column := ⟨k.val%1024/256,by omega⟩
  let j : Index := ⟨k.val%256,by omega⟩
  have eq : entry r c j = k := by
    apply Fin.ext
    simp only [entry,r,c,j]
    omega
  exact eq ▸ h r c j

def addTerms (f : Column → F) : List Column → F
  | [] => 0
  | c :: cs => f c + addTerms f cs

theorem sumSub (f g : Column → F) (cs : List Column) :
    addTerms f cs - addTerms g cs = addTerms (fun c => f c - g c) cs := by
  induction cs with
  | nil => simp only [addTerms]; grind -cutsat
  | cons c cs ih => simp only [addTerms, ← ih]; grind -cutsat

theorem sumSame (f g : Column → F) (cs : List Column)
    (h : ∀ c ∈ cs, f c = g c) : addTerms f cs = addTerms g cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [addTerms, addTerms, h c (by simp), ih (fun i hi => h i (List.mem_cons_of_mem c hi))]

theorem oneTerm (f g : Column → F) (cs : List Column) (once : cs.Nodup)
    (p : Column) (hp : p ∈ cs) (rest : ∀ c, c ≠ p → f c = g c)
    (same : addTerms f cs = addTerms g cs) : f p = g p := by
  induction cs with
  | nil => simp at hp
  | cons c cs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp once
    rw [addTerms, addTerms] at same
    by_cases e : c = p
    · subst c
      have eq := sumSame f g cs (fun i hi => rest i (fun he => fresh (he ▸ hi)))
      rw [eq] at same
      grind -cutsat
    · rw [rest c e] at same
      exact ih nd ((List.mem_cons.mp hp).resolve_left (Ne.symm e)) (by grind -cutsat)

/-- A row of four pointwise products, before inverse transformation. -/
def dot (a : Matrix) (r : Row) (x : Mask w) (j : Index) : F :=
  addTerms (fun c => a (entry r c j) * sample x c j) (digits 4).xs

/-- Scaling every input evaluation scales the corresponding row product. -/
theorem dotScale {u : Nat} (a : Matrix) (r : Row) (x : Mask w) (y : Mask u)
    (j : Index) (s : F) (h : ∀ c, sample x c j = s * sample y c j) :
    dot a r x j = s * dot a r y j := by
  suffices go : ∀ cs : List Column,
      addTerms (fun c => a (entry r c j) * sample x c j) cs =
      s * addTerms (fun c => a (entry r c j) * sample y c j) cs from go _
  intro cs
  induction cs with
  | nil => simp only [addTerms]; grind -cutsat
  | cons c cs ih => rw [addTerms,addTerms,h,ih]; grind -cutsat

/-- A linearity step for translating the entire mask box. -/
theorem dotSub {u v : Nat} (a : Matrix) (r : Row)
    (x : Mask w) (y : Mask u) (z : Mask v)
    (h : ∀ c, maskPoly z c = fun i => maskPoly x c i - maskPoly y c i) :
    dot a r z = fun j => dot a r x j - dot a r y j := by
  funext j
  unfold dot
  rw [sumSub]
  apply sumSame
  intro c _
  unfold sample
  rw [h,transformSub]
  grind -cutsat

noncomputable def coeffs (a : Matrix) (r : Row) (x : Mask w) : Poly :=
  inverse (dot a r x)

noncomputable def image (a : Matrix) (x : Mask w) : Image :=
  fun k => (coeffs a ⟨k.val/256,by omega⟩ x ⟨k.val%256,by omega⟩).val

def Small (x : Signed) := ∀ i, -2 ≤ x i ∧ x i ≤ 2

private theorem rollSmall (x : Signed) (h : Small x) (n : Nat) : Small (roll x n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero =>
      have := ih (Fin.last 255)
      change -2 ≤ -roll x n (Fin.last 255) ∧ -roll x n (Fin.last 255) ≤ 2
      omega
    | succ k => exact ih k.castSucc

theorem actionSmall (x : Signed) (hx : Small x) (c : Challenge) (i : Index) :
    -78 ≤ action x c.val i ∧ action x c.val i ≤ 78 := by
  have aux (ts : List Term) :
      -2 * (ts.length : Int) ≤ action x ts i ∧ action x ts i ≤ 2 * (ts.length : Int) := by
    induction ts with
    | nil => simp [action]
    | cons e ts ih =>
      have := rollSmall x hx e.1.val i
      simp only [List.length_cons,action]
      split <;> omega
  have h := aux c.val
  rw [c.property] at h
  exact h

structure Secrets where
  s1 : Column → Signed
  s2 : Row → Signed
  first : ∀ c, Small (s1 c)
  second : ∀ r, Small (s2 r)

abbrev Full := Row → Signed
abbrev Vector := Vec 1024

def unpack (x : Vector) (c : Column) : Signed := fun i => x (maskIndex c i)
def pack (x : Column → Signed) : Vector :=
  fun i => x ⟨i.val / 256,by omega⟩ ⟨i.val % 256,by omega⟩
def reduce (x : Vector) : Mask 8380417 := fun i => residue (x i)

theorem unpackPack (x : Column → Signed) (c : Column) : unpack (pack x) c = x c := by
  funext i
  have e : (⟨(maskIndex c i).val/256,by omega⟩ : Column) = c :=
    Fin.ext (by simp only [maskIndex]; omega)
  have f : (⟨(maskIndex c i).val%256,by omega⟩ : Index) = i :=
    Fin.ext (by simp only [maskIndex]; omega)
  unfold unpack pack
  rw [e,f]

theorem reducedPoly (x : Vector) (c : Column) :
    maskPoly (reduce x) c = liftPoly (unpack x c) := by
  funext i
  apply Fin.ext
  exact Nat.mod_eq_of_lt (residue (x (maskIndex c i))).isLt

def mat (a : Matrix) (x : Vector) (r : Row) : Signed :=
  fun i => (coeffs a r (reduce x) i).val

theorem matSpec (a : Matrix) (x : Vector) (r : Row) :
    spectrum (mat a x r) = dot a r (reduce x) := by
  have e : liftPoly (mat a x r) = coeffs a r (reduce x) := by
    funext i
    apply Fin.ext
    simp only [liftPoly,mat,residue]
    omega
  unfold spectrum
  rw [e,coeffs,forwardInverse]

def relation (a : Matrix) (sk : Secrets) : Full :=
  fun r i => (mat a (pack sk.s1) r i + sk.s2 r i) % 8380417

private theorem modSpec (x : Signed) :
    spectrum (fun i => x i % 8380417) = spectrum x := by
  apply congrArg transform
  funext i
  simp only [liftPoly,residue,Int.emod_emod]

theorem publicSpec (a : Matrix) (sk : Secrets) (r : Row) (j : Index) :
    spectrum (relation a sk r) j =
      dot a r (reduce (pack sk.s1)) j + spectrum (sk.s2 r) j := by
  have e := modSpec (fun i => mat a (pack sk.s1) r i + sk.s2 r i)
  exact (congrFun e j).trans ((addSpec _ _ j).trans
    (congrArg (· + spectrum (sk.s2 r) j) (congrFun (matSpec a (pack sk.s1) r) j)))

def delta (sk : Secrets) (c : Challenge) : Vector :=
  pack (fun col => action (sk.s1 col) c.val)

def displacement (sk : Secrets) (f : Expand) (v : Seeds) (i : Fin 1024) : Shift 78 :=
  ⟨delta sk (f v) i, actionSmall _ (sk.first _) _ _⟩

def respond (y : Vector) (sk : Secrets) (c : Challenge) : Vector :=
  fun i => y i + delta sk c i

theorem moved (a : Matrix) (sk : Secrets) (y : Vector) (c : Challenge) (r : Row) (j : Index) :
    spectrum (mat a (respond y sk c) r) j - spectrum (mat a y r) j =
      factor j c.val * dot a r (reduce (pack sk.s1)) j := by
  have sub (col : Column) :
      maskPoly (reduce (delta sk c)) col = fun i =>
        maskPoly (reduce (respond y sk c)) col i - maskPoly (reduce y) col i := by
    simp only [reducedPoly]
    funext i
    rw [show liftPoly (unpack (respond y sk c) col) i =
      liftPoly (unpack y col) i + liftPoly (unpack (delta sk c) col) i from residueAdd _ _]
    grind -cutsat
  rw [matSpec,matSpec, ← congrFun (dotSub a r _ _ _ sub) j]
  apply dotScale
  intro col
  unfold sample
  rw [reducedPoly,reducedPoly,delta,unpackPack,unpackPack]
  exact actionSpec _ _ _


def residual (a : Matrix) (u : Full) (x : Vector) (c : Challenge) : Full :=
  fun r i => (mat a x r i - action (u r) c.val i) % 8380417

theorem residueSame {x y : Int} (e : residue x = residue y) :
    x % 8380417 = y % 8380417 := by
  have h := congrArg Fin.val e
  simp only [residue] at h
  omega

/-- The simulator uses the full relation t. The real check uses s₂ and y.
    Their residuals agree for every seed, even on a rejected attempt. -/
theorem residualEq (a : Matrix) (sk : Secrets) (y : Vector) (c : Challenge) :
    residual a sk.s2 y c = residual a (relation a sk) (respond y sk c) c := by
  funext r
  let lhs : Signed := fun i => mat a y r i - action (sk.s2 r) c.val i
  let rhs : Signed := fun i => mat a (respond y sk c) r i - action (relation a sk r) c.val i
  have e : spectrum lhs = spectrum rhs := by
    funext j
    unfold lhs rhs
    rw [subSpec,subSpec,actionSpec,actionSpec,publicSpec]
    have shift := moved a sk y c r j
    grind -cutsat
  have eq : liftPoly lhs = liftPoly rhs := injective e
  funext i
  exact residueSame (congrFun eq i)

def high (x : Int) : Int := ((x % 8380417 + 95231) / 190464) % 44

def lowPart (x : Int) : Int :=
  let v := x % 8380417 - 190464 * high x
  if v > 4190208 then v - 8380417 else v

private def rounded (x : Int) : Int :=
  if x % 8380417 > 8285184 then 0 else (x % 8380417 + 95231) / 190464

private theorem high_eq (x : Int) : high x = rounded x := by
  unfold high rounded
  split <;> omega

private theorem wrap (r e : Int) (he : -95232 < e ∧ e < 95232) :
    (r + e) % 8380417 = r % 8380417 + e ∨
      (r + e) % 8380417 = r % 8380417 + e - 8380417 ∨
      (r + e) % 8380417 = r % 8380417 + e + 8380417 := by
    have h : (r + e) / 8380417 = r / 8380417 ∨
        (r + e) / 8380417 = r / 8380417 + 1 ∨
        (r + e) / 8380417 = r / 8380417 - 1 := by omega
    rcases h with h|h|h <;> omega

theorem highStable (r : Int) (e : Shift 78)
    (guardLo : -95154 < lowPart r) (guardHi : lowPart r < 95154) :
    high (r + e.val) = high r := by
  have := e.property
  have carry := wrap r e.val (by omega)
  simp only [lowPart, high_eq, rounded] at *
  rcases carry with h|h|h <;> split at guardLo <;> split at guardHi <;> split <;> omega

/-- FIPS 204 Algorithm 40 at ML-DSA-44 parameters, with a Boolean hint. -/
def useHint (h : Bool) (x : Int) : Int :=
  if h then
    if lowPart x > 0 then (high x + 1) % 44 else (high x - 1) % 44
  else high x

private theorem cyclicUp (x : Int) :
    (high x + 1) % 44 = if high x = 43 then 0 else high x + 1 := by
  unfold high
  split <;> omega

private theorem cyclicDown (x : Int) :
    (high x - 1) % 44 = if high x = 0 then 43 else high x - 1 := by
  unfold high
  split <;> omega

set_option maxHeartbeats 2000000 in
theorem hintCorrect (x u : Int) (hu : -95232 < u ∧ u < 95232) :
    useHint (decide (high x ≠ high (x + u))) x = high (x + u) := by
  by_cases h : high x = high (x + u)
  · simp [useHint, h]
  simp only [useHint, decide_eq_true h, if_true, cyclicUp, cyclicDown]
  have carry := wrap x u hu
  simp only [lowPart, high_eq, rounded] at h ⊢
  rcases carry with hc|hc|hc <;> split at h <;> split at h <;>
    (repeat' first | omega | split)

#print axioms hintCorrect

def encode (v : Image) : Digits :=
  fun j => ⟨(high (v j)).toNat, by unfold high; omega⟩

#print axioms actionSmall
#print axioms residualEq
#print axioms highStable

end
end LatticePost.Sign44
