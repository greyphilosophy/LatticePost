import Lean
open Lean

/-! Offline audit only. The environment being tested imports Claim and nothing
    else at the top level. Lean's metaprogramming library runs the audit and
    is not added to the audited imports. -/
def goal := `LatticePost.Fixed.Hard

def trial (nm : Name) (ty term : Expr) : Declaration :=
  .thmDecl { name := nm, levelParams := [], type := ty, value := term }

def tryDecl (e : Kernel.Environment) (d : Declaration) :=
  e.addDeclCore 0 d none

def scan (e : Kernel.Environment) : IO Unit := do
  let mut all := 0
  let mut mono := 0
  let mut one := 0
  let mut more := 0
  let mut yes := 0
  let mut mismatch := 0
  let mut restricted := 0
  for (n,info) in e.constants do
    all := all+1
    let levels ← match info.levelParams with
      | [] => mono := mono + 1; pure []
      | [_] => one := one + 1; pure [Level.zero]
      | _ => more := more+1; continue
    let d := trial `AuditCandidate (mkConst goal) (mkConst n levels)
    match tryDecl e d with
    | .ok _ =>
      IO.println s!"MATCH {n}"
      yes := yes+1
    | .error (.declTypeMismatch ..) => mismatch := mismatch + 1
    | .error (.unknownConstant ..) =>
      if info.isUnsafe || info.isPartial then restricted := restricted+1
      else throw (IO.userError s!"unexpected unknown constant {n}")
    | .error (.other msg) =>
      if info.isUnsafe || info.isPartial then restricted := restricted+1
      else throw (IO.userError s!"unexpected error {n}: {msg}")
    | .error _ => throw (IO.userError s!"unexpected kernel error on {n}")
  IO.println s!"typeMismatch={mismatch} unsafeOrPartial={restricted}"
  IO.println s!"total={all} monomorphic={mono} oneUniverse={one} higher={more} accepted={yes}"
  if yes != 0 then throw (IO.userError "unexpected proof")

def delta (e : Kernel.Environment) : Nat :=
  e.getDiagnostics.unfoldCounter.foldl (fun count _ num => count+num) 0

def dependencies (env : Environment) : IO Unit := do
  let e := env.toKernelEnv
  for n in [goal, `LatticePost.Fixed.probability, `LatticePost.Fixed.score, `LatticePost.Fixed.run] do
    let mut refs := #[]
    for (id, ci) in e.constants do
      if env.getModuleIdxFor? id == env.getModuleIdxFor? goal then
        if ci.type.getUsedConstants.contains n || ((ci.value? true).any (fun a => a.getUsedConstants.contains n)) then
          refs := refs.push id
    IO.println s!"{n} direct users: {refs}"

def exampleCheck (e : Kernel.Environment) : IO Unit := do
  -- No hypothesis was added to the trusted environment. This term is an implication.
  let e := (e.resetDiag).enableDiag true
  let impl := mkForall `h .default (mkConst `False) (mkConst goal)
  let v := mkLambda `h .default (mkConst `False)
    (mkApp2 (mkConst `False.elim [.zero]) (mkConst goal) (mkBVar 0))
  match tryDecl e (trial `FromFalse impl v) with
  | .ok e' =>
    IO.println s!"False -> Hard passed, kernel delta={delta e'}"
    unless delta e' == 0 do throw (IO.userError "unexpected delta")
  | .error _ => throw (IO.userError "failed implication")
  -- Contrast implicit reduction work on a tiny proof, with the same proof
  -- node count apart from natural literal encodings.
  for m in [0,4,16,64,256] do
    let a := mkApp (mkConst `LatticePost.FiniteGap.productTo) (mkNatLit m)
    let answer := (List.range m).foldl (fun z i => z*(208+i)) 1
    let ty := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Nat) a (mkNatLit answer)
    let val := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Nat) a
    match tryDecl e (trial `ProductTest ty val) with
    | .ok e' => IO.println s!"kernel productTo {m}: delta={delta e'}"
    | .error _ => throw (IO.userError "failed product check")

-- Tree size counts each occurrence. Metadata has no logical meaning.
def levelUnits : Level → Nat
  | .succ a => 1 + levelUnits a
  | .max a b | .imax a b => 1 + levelUnits a + levelUnits b
  | _ => 1

def units : Expr → Nat
  | .const _ ls => 1 + (ls.map levelUnits).sum
  | .sort l => 1 + levelUnits l
  | .app a b | .lam _ a b _ | .forallE _ a b _ => 1 + units a + units b
  | .letE _ a b c _ => 1 + units a + units b + units c
  | .proj _ _ a => 2 + units a
  | .mdata _ a => units a
  | .lit (.natVal n) => 2 + n.log2 / 64
  | .lit (.strVal s) => 2 + s.utf8ByteSize / 8
  | _ => 1

def declParts : ConstantInfo → IO (Declaration × Expr)
  | .thmInfo t => pure (.thmDecl t,t.value)
  | .defnInfo d => pure (.defnDecl d,d.value)
  | ci => throw (IO.userError s!"unexpected declaration {ci.name}")

def priceProof (e : Kernel.Environment) (modName : Name) : IO Unit := do
  -- The second import supplies *candidate terms* only. Replay them in a
  -- clean Claim environment, with no new axiom or other trusted extension.
  let ext ← importModules #[{module := modName}] {} 0
  let key := if modName == `Hardness.Control then `LatticePost.Fixed.idleHard else `LatticePost.Fixed.finish
  let some idx := ext.getModuleIdxFor? key
    | throw (IO.userError "missing proof module")
  let items := ext.header.moduleData[idx]!.constants
  let mut env := e
  let mut size := 0
  let mut cost := 0
  let mut added := 0
  for _ in [:items.size] do
    for ci in items do
      if (env.find? ci.name).isSome then continue
      if ci.isUnsafe || ci.isPartial then throw (IO.userError "unsafe declaration")
      let (d,v) ← declParts ci
      if !(ci.type.getUsedConstants ++ v.getUsedConstants).all (fun n => (env.find? n).isSome) then continue
      let count := 1 + ci.levelParams.length + units ci.type + units v
      match tryDecl ((env.resetDiag).enableDiag true) d with
      | .ok e' =>
        env := e'
        IO.println s!"replay {ci.name}: size={count}, delta={delta e'}"
        size := size+count
        cost := cost+delta e'
        added := added+1
      | .error _ => throw (IO.userError s!"failed to replay {ci.name}")
    if added == items.size then break
  if added != items.size then throw (IO.userError "missing dependencies")
  IO.println s!"{modName}: replayed={added}, size={size}, delta={cost}, total={size+cost}"
  if modName == `Hardness.Control then return
  let fromEdge := mkApp (mkConst `LatticePost.Fixed.finish) (mkBVar 0)
  let edge := mkConst `LatticePost.Fixed.Edge
  let impl := mkForall `u .default edge (mkConst goal)
  let pf := mkLambda `u .default edge fromEdge
  match tryDecl ((env.resetDiag).enableDiag true) (trial `FromEdge impl pf) with
  | .ok after =>
    IO.println s!"Edge -> Hard passed, kernel delta={delta after}"
    unless delta after == 0 do throw (IO.userError "conversion required for wrapper")
  | .error _ => throw (IO.userError "failed Edge wrapper")
  let extra := 1 + units (mkConst goal) + units fromEdge
  unless extra == 5 do throw (IO.userError "wrapper size mismatch")
  IO.println s!"Edge elimination wrapper size={extra}"

def contradictionSize : IO Unit := do
  let test := mkApp2 (mkConst `False.elim [.zero]) (mkConst goal) (mkConst `Contradiction)
  let extra := 1 + units (mkConst goal) + units test
  unless extra == 8 do throw (IO.userError "wrapper size mismatch")
  IO.println s!"False elimination wrapper size={extra}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Hardness.Claim}] {} 0
  let e := env.toKernelEnv
  unless (e.find? goal).isSome do throw (IO.userError "target missing")
  unless (e.find? `AuditCandidate).isNone do throw (IO.userError "name collision")
  let good := trial `AuditCandidate (mkConst `True) (mkConst `True.intro)
  unless (tryDecl e good).isOk do throw (IO.userError "positive control failed")
  IO.println "positive control True.intro accepted"
  contradictionSize
  exampleCheck e
  dependencies env
  scan e
  priceProof e `Hardness.Control
  priceProof e `Hardness.Compact
