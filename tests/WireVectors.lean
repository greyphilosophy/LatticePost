import Challenge44
import WirePacket
import Recall44

/-! Executable checks on public patterns. The optional files are public fixture packets. -/
open LatticePost LatticePost.Stream LatticePost.Wire LatticePost.Wide.ForgeryGame
open LatticePost.Seeded LatticePost.ClassicalGame

def pattern (i : Nat) : Byte := Fin.ofNat 256 (13*i+7)
def data (n : Nat) : Bytes n := fun i => pattern i.val

def hexDigit (x : Nat) := Char.ofNat (if x < 10 then 48+x else 87+x)
def hex (xs : List Byte) :=
  String.mk (xs.flatMap fun b => [hexDigit (b.val/16),hexDigit (b.val%16)])

def showRole (name : String) (a : Role) : IO Unit := do
  let x := render a
  if (parseRole x).isNone then throw (IO.userError s!"Rejected {name}")
  IO.println s!"{name} {if x.1 then 128 else 256} {hex x.2}"

def unknown (x : Raw) : IO Unit := do
  if (parseRole x).isSome then throw (IO.userError "Accepted a malformed input")

def testSignature (i : ProfileId) : IO Unit := do
  let p : Payload := ⟨i,data (capacity i)⟩
  let m := asFrame p
  let z : Response := fun j => lo m j + if j.val%2 = 0 then 0 else (Wide.width i : Int) - 1
  let hint : Hint := fun j => decide (j.val%29 = 0)
  let bytes := packSig (data 48,z,hint)
  let some (got,_) := submission (code i) bytes
    | throw (IO.userError "Rejected a canonical packet")
  if framed got != framed p then throw (IO.userError "Payload mismatch")
  IO.println s!"signature {code i} {hex bytes}"
  if i.val = 0 then
    for broken in [bytes.drop 1, bytes ++ [0], bytes.set 3249 0, bytes.set 3308 56,
        bytes.set 3305 0, bytes.set 3302 1, bytes.set 48 0 |>.set 49 0 |>.set 50 0] do
      if (parseSig broken).isSome then throw (IO.userError "Accepted a malformed packet")
    if (submission 4 bytes).isSome then throw (IO.userError "Accepted an unknown tag")

/-- Execute the accepted-residue list from Sign44.used and the bounded
    expansion directly on public boundary patterns. -/
def sampling44 : IO Unit := do
  for i in List.finRange 33 do
    let d := Sign44.source i
    let cut := 2^32 / d * d
    for skips in [45,46] do
      let x : Sign44.RandomMask := fun j =>
        let n := if j.val < skips then cut else if j.val = skips then cut-1
          else (2654435761*j.val) % cut
        Fin.ofNat (2^32) n
      let xs := ((List.ofFn x).filterMap (Sign44.maskWord i).read).take 1024
      let bytes : List Byte := if xs.length < 1024 then [0] else
        1 :: xs.flatMap fun a => (List.range 3).map fun k => Fin.ofNat 256 (a.val / 256^k)
      IO.println s!"mask44 {code i} {hex bytes}"
  for n in [0,1,2,3] do
    let js : Sign44.Chunk := fun j =>
      if n = 0 then 0 else if n = 1 then 255 else if n = 2 then
        (if j.val < 209 then 255 else Fin.ofNat 256 (j.val+8)) else pattern j.val
    match Sign44.expand (fun _ => 165) js with
    | none => IO.println s!"ball44 {n} 00"
    | some c =>
      let coeffs : List Byte := (List.finRange 256).map fun j =>
        match c.val.find? (fun t => t.1 == j) with
        | none => 0
        | some t => if t.2 then 255 else 1
      IO.println s!"ball44 {n} {hex (1 :: coeffs)}"

def main (packets : List String) : IO Unit := do
  sampling44
  for path in packets do
    let raw := (← IO.FS.readBinFile path).toList.map UInt8.toFin
    let t :: sig := raw | throw (IO.userError "Empty packet")
    if sig.length = 2420 then
      let some (msg,original) := Recall44.convert (t,sig)
        | throw (IO.userError "Rejected a verified ML-DSA-44 fixture")
      if original != sig then throw (IO.userError "Signature changed during conversion")
      if (Recall44.convert (t,sig.drop 1)).isSome || (Recall44.convert (4,sig)).isSome then
        throw (IO.userError "Accepted malformed ML-DSA-44 input")
      IO.println s!"recovered44 {t} {hex msg}"
    else
      let some (got,_) := submission t sig
        | throw (IO.userError "Rejected an OpenSSL-verified fixture")
      IO.println s!"recovered {t} {hex (framed got)}"
  showRole "root" (.root (data 32))
  for i in List.finRange 30 do showRole "matrix" (.matrix (data 32) i)
  for i in List.finRange 11 do showRole "short" (.short (data 64) i)
  showRole "ball" (.ball (data 48))
  showRole "challenge" (.challenge (data 64,fun i => Fin.ofNat 16 (5*i.val+3)))
  showRole "key" (.keyHash (data 32) (fun i => Fin.ofNat 1024 (73*i.val+19)))
  for i in List.finRange 33 do
    let p : Payload := ⟨i,data (capacity i)⟩
    showRole "message" (.message (data 64) p)
    testSignature i
  for t in List.finRange 256 do
    IO.println s!"tag {t} {((profile t).map capacity).getD 0}"
    IO.println s!"tag44 {t} {((profile t).map Codec44.capacity).getD 0}"
  let p : Payload := ⟨0,data 160⟩
  let msg := messageBytes (data 64) p
  for x in [msg.set 64 1, msg.set 66 0, msg.set 101 1, msg.set 102 2, msg ++ [0],
      msg.drop 1, List.ofFn (data 32) ++ [6,4], List.ofFn (data 64) ++ [11,0],
      List.ofFn (data 64) ++ [0,1], []] do
    unknown (false,x)
  for indices in [[5,0],[0,6],[6,5],[1]] do unknown (true,List.ofFn (data 32) ++ indices)
