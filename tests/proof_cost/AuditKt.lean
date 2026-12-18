import Lean
open Lean

/-! Replay the short proof language against precisely the frozen Claim imports.
    The driver itself is not part of that environment. -/

def target : Name := `LatticePost.Fixed.Hard
def resultName : Name := `InfoCandidate

def trial (ty term : Expr) : Declaration :=
  .thmDecl { name := resultName, levelParams := [], type := ty, value := term }

def refZero (ci : ConstantInfo) : Expr :=
  mkConst ci.name (List.replicate ci.levelParams.length .zero)

def shorts : Array Name :=
  #[`True, `True.intro, `False, `False.elim, `And.intro, `Eq.refl, `id, target]

def shortAtoms (env : Kernel.Environment) : IO (Array Expr) := do
  let mut out := #[]
  for key in shorts do
    let some ci := env.find? key | throw (IO.userError s!"missing atom {key}")
    out := out.push (refZero ci)
  return out

def collect (e : Kernel.Environment) : IO (Array Expr) := do
  let mut cs := #[]
  for (_,ci) in e.constants do cs := cs.push ci
  let sorted := cs.qsort (fun a b => Name.lt a.name b.name)
  unless sorted.size ≤ 32768 + 65536 do throw (IO.userError "dictionary overflow")
  return sorted.map refZero

-- Only genuine typing failures are counted. Any timeout, depth limit, memory
-- limit, interruption or unexpected exception invalidates the entire audit.
def reject (e : Kernel.Environment) (body : Expr) : IO Unit := do
  let decl := trial (mkConst target) body
  match e.addDeclCore 0 decl none with
  | .ok _ => throw (IO.userError s!"ACCEPTED: {body}")
  | .error (.declTypeMismatch ..) | .error (.funExpected ..) | .error (.typeExpected ..)
  | .error (.appTypeMismatch ..) | .error (.letTypeMismatch ..)
  | .error (.exprTypeMismatch ..) => pure ()
  | .error (.unknownConstant _ n) =>
    let some ci := e.find? n | throw (IO.userError s!"unknown: {n}")
    unless ci.isUnsafe || ci.isPartial do throw (IO.userError s!"unknown safe: {n}")
  | .error (.other msg) =>
    let restricted := body.getUsedConstants.any fun n =>
      (e.find? n).any (fun c => c.isPartial || c.isUnsafe)
    unless restricted do throw (IO.userError s!"unclassified error {msg} for {body}")
  | .error _ => throw (IO.userError s!"inconclusive kernel check for {body}")

def binary (op : Nat) (a b : Expr) : Expr :=
  match op with
  | 0 => mkApp a b
  | 1 => mkLambda .anonymous .default a b
  | _ => mkForall .anonymous .default a b

-- All complete closed parses through four bytes. A binary tree has only
-- one internal node at this length. A let has just three single-byte leaves.
def small (env : Kernel.Environment) (a d : Array Expr) : IO Unit := do
  for x in a ++ d do reject env x
  IO.println s!"atoms={a.size + d.size}"
  unless a.size == 8 && d.size == 86851 do throw (IO.userError "dictionary size differs")
  let mut count := 0
  let smallD := d.extract 0 32768
  let first := a ++ smallD
  for op in [:3] do
    let extra := if op == 0 then #[] else #[mkBVar 0]
    for x in a do
      for y in first ++ extra do
        reject env (binary op x y)
        count := count+1
    for x in smallD do
      for y in a ++ extra do
        reject env (binary op x y)
        count := count+1
    IO.println s!"op={op} cumulative binary={count}"
  let mut numLet := 0
  for x in a do
    for y in a do
      for z in a.push (mkBVar 0) do
        reject env (mkLet .anonymous x y z)
        numLet := numLet+1
  IO.println s!"lets={numLet} shortComplete={numLet+count+a.size+d.size}"
  unless numLet+count+a.size+d.size == 1639192 + d.size do throw (IO.userError "short count mismatch")


def decode (a d : Array Expr) (b : ByteArray) :
    Nat → Nat → Nat → Option (Expr × Nat)
  | 0, _, _ => none
  | fuel+1, depth, i => do
    if i ≥ b.size then return ← none
    let tag := b[i]!.toNat
    if tag ≤ 2 then
      let (x,j) ← decode a d b fuel depth (i+1)
      let (y,k) ← decode a d b fuel (if tag == 0 then depth else depth+1) j
      return (binary tag x y,k)
    else if tag == 3 then
      let (x,j) ← decode a d b fuel depth (i+1)
      let (y,k) ← decode a d b fuel depth j
      let (z,l) ← decode a d b fuel (depth+1) k
      return (mkLet .anonymous x y z,l)
    else if tag < 8 then
      guard (tag-4 < depth)
      return (mkBVar (tag-4),i+1)
    else if tag < 16 then
      return (a[tag-8]!,i+1)
    else if tag < 144 then
      guard (i+1 < b.size)
      return (d[(tag-16)*256+b[i+1]!.toNat]!,i+2)
    else
      guard (tag == 144 && i+2 < b.size)
      let k := 32768 + b[i+1]!.toNat*256 + b[i+2]!.toNat
      guard (k < d.size)
      return (d[k]!,i+3)

def nibble (c : Char) : IO Nat := do
  if c >= '0' && c <= '9' then return c.toNat - 48
  if c >= 'a' && c <= 'f' then return c.toNat - 87
  throw (IO.userError "bad hex digit")

def readBytes (s : String) : IO ByteArray := do
  if s.length%2 != 0 then throw (IO.userError "odd hex length")
  let mut b := ByteArray.empty
  let mut x := 0
  let mut even := true
  for c in s.toList do
    let q ← nibble c
    if even then x := q else b := b.push (UInt8.ofNat (16*x+q))
    even := !even
  return b

-- A flat arity check before recursive decoding. This also rejects very
-- deep incomplete outputs without using the system recursion stack.
def hasShape (b : ByteArray) : Bool := Id.run do
  let mut pending := 1
  let mut skip := 0
  for t in b.data do
    if skip > 0 then
      skip := skip-1
      continue
    if pending == 0 then return false
    pending := pending-1
    if t < 3 then pending := pending+2
    else if t == 3 then pending := pending+3
    else if t < 16 then pure ()
    else if t < 144 then skip := 1
    else if t == 144 then skip := 2
    else return false
  return pending == 0 && skip == 0

def longAudit (path : String) (env : Kernel.Environment) (a d : Array Expr) : IO Unit := do
  let f ← IO.FS.Handle.mk path .read
  let mut n := 0
  let mut parses := 0
  let mut mx := 0
  repeat
    let row ← f.getLine
    if row.isEmpty then break
    let some s := (row.splitOn " ").head? | throw (IO.userError "missing record")
    let b ← readBytes s
    unless b.size > 4 do throw (IO.userError "expected a long output")
    if b[0]! == 145 then throw (IO.userError "unresolved source escape")
    n := n+1
    if !hasShape b then continue
    if let some (term,last) := decode a d b b.size 0 0 then
      if last == b.size then
        reject env term
        parses := parses+1
        mx := max mx last
  unless n == 442569 && parses == 12575 && mx == 11 do throw (IO.userError "empty long-output audit")
  IO.println s!"longDistinct={n} longComplete={parses} maxCompleteBytes={mx} accepted=0"

def positive (env : Kernel.Environment) (a d : Array Expr) (tag : String) (ty : Expr) : IO Unit := do
  let b ← readBytes tag
  let some (term,last) := decode a d b b.size 0 0 | throw (IO.userError "failed control parse")
  unless hasShape b && last == b.size && (env.addDeclCore 0 (trial ty term) none).isOk do
    throw (IO.userError s!"positive control failed for {tag}")
  IO.println s!"control accepted {tag}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Hardness.Claim}] {} 0
  let e := env.toKernelEnv
  unless (e.find? resultName).isNone do throw (IO.userError "name collision")
  let a ← shortAtoms e
  let d ← collect e
  unless (e.addDeclCore 0 (trial (mkConst `True) a[1]!) none).isOk do
    throw (IO.userError "failed True control")
  IO.println s!"positive True.intro, imported={d.size}, short={a.size}"
  positive e a d "09" (mkConst `True)
  positive e a d "010f04" (mkForall `h .default (mkConst target) (mkConst target))
  positive e a d "00000e0809" (mkConst `True)
  let some path := args.head? | throw (IO.userError "pass tape outputs")
  longAudit path e a d
  small e a d
  IO.println "PASS"
