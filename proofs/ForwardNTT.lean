import Butterfly

/-! Each forward stage preserves the evaluation of the selected block
    at its output root. This argument quantifies over every input vector. -/
namespace LatticePost.Reference.NTT
open Transform
open scoped Lean.Grind

def span (p : Buffer) (x : F) : Nat → Nat → F
  | 0, _ => 0
  | n+1, a => p a + x * span p x n (a+1)

theorem spanList (p : Buffer) (x : F) (n a : Nat) :
    span p x n a = eval (List.ofFn fun k : Fin n => p (a + k.val)) x := by
  induction n generalizing a with
  | zero => rw [span,List.ofFn_zero,eval]
  | succ n ih =>
    rw [span,List.ofFn_succ,eval,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.add_assoc,Nat.add_comm 1]

theorem append (p : Buffer) (x : F) (n m a : Nat) :
    span p x (n+m) a = span p x n a + x^n * span p x m (a+n) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.zero_add,span,show x^0 = 1 by rfl,Nat.add_zero]
    grind -cutsat
  | succ n ih =>
    rw [Nat.succ_add,span,span, ih,show x^(n+1) = x^n*x by rfl,
      show a+1+n = a+(n+1) by omega]
    grind -cutsat

theorem combine (p q : Buffer) (x y : F) (n a b c : Nat)
    (h : ∀ k, k < n → q (a+k) = p (b+k) + y * p (c+k)) :
    span q x n a = span p x n b + y * span p x n c := by
  induction n generalizing a b c with
  | zero => simp only [span]; grind -cutsat
  | succ n ih =>
    have e := h 0 (by omega)
    simp only [Nat.add_zero] at e
    have step := ih (a+1) (b+1) (c+1) (by
      intro k hk
      simpa only [Nat.add_assoc,Nat.add_comm 1] using h (k+1) (by omega))
    rw [span,span,span,step,e]
    grind -cutsat

theorem cell {w : Nat} (good : w ∈ stages) (j : Index) (p : Buffer)
    (k : Nat) (hk : k < w) :
    forward w p (base w j.val + k) =
      p (base (w+w) j.val + k) + (root j)^w * p (base (w+w) j.val + w + k) := by
  have h : 0 < w := by omega
  have rem : (base w j.val + k) % w = k := by
    unfold base; rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hk]
  have div : (base w j.val + k) / w = j.val / w := by
    unfold base; rw [Nat.mul_add_div h,Nat.div_eq_of_lt hk,Nat.add_zero]
  have same : left w (base w j.val + k) = base (w+w) j.val + k := by
    unfold left group
    rw [rem,div,Nat.div_div_eq_div_mul,Nat.mul_two,base]
  have sign : factor w (base w j.val + k) = (root j)^w := by
    have e : factor w j.val = (root j)^w := by
      obtain ⟨d,rfl⟩ := valid good; exact stagePower d j
    rw [← e]
    simp only [factor,firstHalf,twiddle,group,div]
  unfold forward
  dsimp only
  rw [same,sign,show base (w+w) j.val + k + w = base (w+w) j.val + w + k by omega]

theorem oneStage {w : Nat} (good : w ∈ stages) (j : Index) (p : Buffer) :
    span (forward w p) (root j) w (base w j.val) =
    span p (root j) (w+w) (base (w+w) j.val) := by
  rw [append]
  exact combine _ _ _ _ _ _ _ _ (cell good j p)

def run : List Nat → Buffer → Buffer
  | [], p => p
  | w::ws, p => run ws (forward w p)

def linked : Nat → List Nat → Prop
  | n, [] => n = 1
  | n, w::ws => n = w+w ∧ w ∈ stages ∧ linked w ws

theorem chain {n : Nat} {ws : List Nat} (h : linked n ws) (p : Buffer) (j : Index) :
    run ws p j.val = span p (root j) n (base n j.val) := by
  induction ws generalizing n p with
  | nil =>
    rw [linked] at h
    subst n
    simp only [base,Nat.div_one,Nat.one_mul,run,span]
    grind -cutsat
  | cons w ws ih =>
    rw [linked] at h
    rw [run,ih h.2.2,h.1,oneStage h.2.1]

def buffer (x : Poly) : Buffer := fun i => x (Fin.ofNat 256 i)
def ntt (x : Poly) : Poly := fun j => run stages (buffer x) j.val

theorem forwardEq (x : Poly) : ntt x = transform x := by
  funext j
  have linkedStages : linked 256 stages := by simp [linked,stages]
  have start : base 256 j.val = 0 := by rw [base,Nat.div_eq_of_lt j.isLt,Nat.mul_zero]
  have input : (fun k : Fin 256 => buffer x (0 + k.val)) = x := by
    funext k
    apply congrArg x
    exact Fin.ext (by simp [Fin.ofNat,Nat.mod_eq_of_lt k.isLt])
  rw [ntt,chain linkedStages,start,spanList,input,transform]

#print axioms oneStage
#print axioms forwardEq
end LatticePost.Reference.NTT
