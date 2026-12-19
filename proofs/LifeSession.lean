import LifeWork
import LifeInstall

/-! A single owner makes a finite sequence of calls. Each call can use
    a different profile, cap and response schedule. The signer persists
    across jobs, including when its budget has been disabled. -/
namespace LatticePost.Reference.CSource.Lifetime.Session
open Recovery (Buffer Mode)
set_option maxHeartbeats 1000000

structure Job where
  input : Caller.Input
  tape : Nat → Signer.Event Buffer
  cap : Nat

def job (m : Mode) (q : Job) : Signer.Job Buffer :=
  ⟨Caller.valid m q.input,Caller.prepared q.input,q.cap,q.tape⟩

def run (m : Mode) (s : Signer.State) (q : Job) :=
  Caller.execute m q.input q.tape s.cursor s.left q.cap

def advance (m : Mode) (s : Signer.State) (q : Job) : Signer.State :=
  let r := run m s q
  ⟨s.cursor+r.used,r.left⟩

theorem advanceEq (m : Mode) (s : Signer.State) (q : Job) :
    advance m s q = Signer.advance s (job m q) := by
  simp only [advance,run,Caller.refinement]
  rfl

def finish (m : Mode) (s : Signer.State) (qs : List Job) := qs.foldl (advance m) s

theorem finishEq (m : Mode) (s : Signer.State) (qs : List Job) :
    finish m s qs = Signer.finish s (qs.map (job m)) := by
  simp only [finish,Signer.finish,List.foldl_map,show advance m =
    (fun a q => Signer.advance a (job m q)) from funext fun a => funext (advanceEq m a)]

def history (m : Mode) : Signer.State → List Job → List Work.Op
  | _,[] => []
  | s,q::qs => Work.calls m q.input q.tape s.cursor s.left q.cap ++
      history m (advance m s q) qs

theorem appendWork (s : Work.Slot) (a b : List Work.Op)
    (ok : Work.audit s a = some .idle) :
    Work.audit s (a ++ b) = Work.audit .idle b := by
  induction a generalizing s with
  | nil => cases s <;> simp_all [Work.audit]
  | cons op ops ih =>
    cases s <;> cases op <;> simp only [Work.audit,List.cons_append] at ok ⊢ <;>
      first | contradiction | exact ih _ ok

theorem balanced (m : Mode) (s : Signer.State) (qs : List Job) :
    Work.audit .idle (history m s qs) = some .idle := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    rw [history,appendWork _ _ _ (Work.balanced ..)]
    exact ih _

theorem disabled (m : Mode) (s : Signer.State) (qs : List Job) (noneLeft : s.left = 0) :
    finish m s qs = s ∧ history m s qs = [] := by
  refine ⟨(finishEq ..).trans (Signer.stopped _ _ noneLeft).1,?_⟩
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have same : advance m s q = s := (finishEq m s [q]).trans (Signer.stopped _ _ noneLeft).1
    rw [history,same,ih]
    simp [Work.calls,Work.needed,Caller.Source.empty,noneLeft]

theorem afterError (m : Mode) (s : Signer.State) (q : Job) (qs : List Job)
    (fatal : (run m s q).status = -2) :
    let next := advance m s q
    next.left = 0 ∧ finish m next qs = next ∧ history m next qs = [] := by
  have stop : (advance m s q).left = 0 := by
    simp only [advance,run,Caller.refinement,Caller.observe] at fatal ⊢
    generalize Signer.call _ _ _ _ _ _ = r at fatal ⊢
    obtain ⟨used,status⟩ := r
    cases status <;> simp [Caller.code,Signer.after] at fatal ⊢
  exact ⟨stop,disabled m _ qs stop⟩

theorem scope {α : Type} (m : Mode) (x : Input) (e : Provider) (pk : Buffer)
    (hashes : Bool) (load : Option α) (k : Handle α)
    (ok : (construct m x e pk hashes load).handle = some k) (qs : List Job) :
    let s : Signer.State := ⟨0,k.left⟩
    let r := finish m s qs
    let ops := (construct m x e pk hashes load).calls
    replay e vacant ops = some retained ∧
      r.cursor + r.left ≤ x.budget ∧ Work.audit .idle (history m s qs) = some .idle ∧
      replay e vacant (ops ++ [.freeKey]) = some vacant := by
  obtain ⟨_,b,_,live,closed⟩ := success m x e pk hashes load k ok
  refine ⟨live,?_,balanced ..,closed⟩
  rw [finishEq,← b]
  simpa using (Signer.lifetime ⟨0,k.left⟩ (qs.map (job m))).2

#print axioms advanceEq
#print axioms balanced
#print axioms afterError
#print axioms scope
end LatticePost.Reference.CSource.Lifetime.Session
