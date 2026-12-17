import StreamFinite

/-! Detect the first failed ball expansion before exposing even a rejection. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

/-- Internal labels for a test on PlayQ. These are never wire signatures. -/
def tag (s : Signature) : Signature := (s.1,fun i => 2*s.2.1 i,s.2.2)
def alarm : Signature := (default,fun _ => 1,default)
def untag : Option Signature → Option (Option Signature)
  | none => some none
  | some s => if s.2.1 0 = 1 then none else some (some (s.1,fun i => s.2.1 i / 2,s.2.2))

theorem ordinaryLabel (o : Option Signature) : untag (o.map tag) = some o := by
  cases o with
  | none => rfl
  | some s =>
    have a : 2*s.2.1 0 ≠ 1 := by omega
    have d : (fun i => 2*s.2.1 i / 2) = s.2.1 := by funext i; omega
    simp only [Option.map,tag,untag,if_neg a,d]

theorem alarmLabel : untag (some alarm) = none := rfl

variable (e : Aux) (s : Scheme) (d : DigestFn)

def marked : Scheme where
  point := s.point
  check m z v := if bad e v then some alarm else (s.check m z v).map tag

def stopTest (flag : Bool) : PlayQ b R := .stop (binary b (fun _ => flag = true))

theorem stopEq (act : Wide.Action) (h : Oracle) (u : I → R) (f : Bool) :
    Adaptive.play act (stopTest (b := b) f) h u = if f then energy (coords b) u else 0 := by
  have yes : project (fun _ => True) u = u := by funext i; simp [project]
  have no : project (fun _ => False) u = fun _ => 0 := by funext i; simp [project]
  cases f <;> simp [stopTest,Adaptive.play,binary,probability,test,yes,no,energyZero]

def routeLabel (next : Option Signature → PlayQ b R) (o : Option Signature) :=
  match untag o with
  | none => stopTest true
  | some v => next v

def monitor : SearchQ b R → PlayQ b R
  | .stop => stopTest false
  | .submit _ _ => stopTest false
  | .read op next => .read op (monitor next)
  | .see bs lab next => .see bs lab fun j => monitor (next j)
  | .attempt m next => .sign (request d m) (routeLabel fun o => monitor (next o))

theorem monitorFits {N q t c T : Nat} (tree : SearchQ b R) (fit : Within q t tree)
    (cap : c + q + t ≤ N) (ht : t ≤ T) : FitsQ N c T (monitor d tree) := by
  induction tree generalizing q t c T with
  | stop => rw [monitor,stopTest,FitsQ]; omega
  | submit m sig => rw [monitor,stopTest,FitsQ]; omega
  | read r next ih =>
    rw [QuantumForgery.Within] at fit
    rw [monitor,FitsQ]
    exact ⟨by omega,ih fit.2 (by omega) ht⟩
  | see bs lab next ih =>
    rw [monitor,FitsQ]
    exact ⟨by omega,fun j => ih j (fit j) cap ht⟩
  | attempt m next ih =>
    rw [QuantumForgery.Within] at fit
    rw [monitor,FitsQ]
    refine ⟨by omega,by omega,fun o => ?_⟩
    unfold routeLabel
    split
    · rw [stopTest,FitsQ]; omega
    · exact ih _ (fit.2 _) (by omega) (by omega)

/-- Direct event semantics. The table is never changed by a real attempt. -/
def overflow : SearchQ b R → Oracle → (I → R) → R
  | .stop, _, _ => 0
  | .submit _ _, _, _ => 0
  | .read op next, h, u => overflow next h ((Adaptive.gate op h).act u)
  | .see bs lab next, h, u => sum bs.xs fun j => overflow (next j) h (part lab j u)
  | .attempt m next, h, u => avg Wide.bundles.xs fun z =>
      let msg := request d m
      if bad e (h (s.point msg z)) then energy (coords b) u
      else overflow (next (trial s msg h z)) h u

theorem monitorEq (tree : SearchQ b R) (h : Oracle) (u : I → R) :
    Adaptive.play (real (marked e s)) (monitor d tree) h u = overflow e s d tree h u := by
  induction tree generalizing u with
  | stop | submit _ _ => simp [monitor,stopEq,overflow]
  | read op next ih => rw [monitor,Adaptive.play,overflow,ih]
  | see bs lab next ih => simp only [monitor,Adaptive.play,overflow,ih]
  | attempt m next ih =>
    simp only [monitor,Adaptive.play,real,avgConst _ seedCount,overflow,marked,trial]
    apply congrArg (avg Wide.bundles.xs)
    funext z
    split
    · simp [routeLabel,alarmLabel,stopEq]
    · simp only [routeLabel,ordinaryLabel]
      exact ih _ _

def hitBit (v : Seeds) : R := if bad e v then 1 else 0
def badMean : R := avg seeds.xs (hitBit e)

theorem hitPos : 0 ≤ (badMean e : R) := by
  refine meanPos _ fun v => ?_
  unfold hitBit
  split
  · exact Preorder.le_of_lt OrderedRing.zero_lt_one
  · exact Preorder.le_refl _

#print axioms ordinaryLabel
#print axioms alarmLabel
#print axioms monitorFits
#print axioms monitorEq
#print axioms hitPos
end
end LatticePost.Stream
