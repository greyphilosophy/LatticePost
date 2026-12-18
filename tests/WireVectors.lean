import Challenge44
import WirePacket
import Byte44
import Domain44
import PackedLoops
import InputWords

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

def checkCanonical44 (raw : List Byte) : IO Unit := do
  let some s := Sign44.parseSig raw
    | throw (IO.userError "Rejected canonical ML-DSA-44 fields")
  if Sign44.packSig s != raw then throw (IO.userError "Signature did not round trip")

def testSignature44 (i : ProfileId) : IO Unit := do
  let payload := data (Codec44.capacity i)
  let base := Sign44.lower i payload
  let z : Sign44.Vector := fun j =>
    base j + if j.val % 2 = 0 then 0 else (Codec44.width i : Int) - 1
  let hints : Sign44.Hint := fun j => decide (j.val % 13 = 0)
  let raw := Sign44.packSig (data 32,z,hints)
  checkCanonical44 raw
  let some (msg,_) := Recall44.convert (code i,raw)
    | throw (IO.userError "Could not recover boundary pattern")
  if msg != Sign44.framed i payload then throw (IO.userError "Recovered a different frame")
  IO.println s!"signature44 {code i} {hex raw}"
  IO.println s!"message44 256 {hex (List.ofFn (data 64) ++ [0,0] ++ msg)}"
  if i.val = 0 then
    -- Wrong lengths, duplicate index, nonzero padding, decreasing or
    -- excessive cumulative count, out-of-range response.
    for broken in [raw.drop 1, raw ++ [0], raw.set 2337 0, raw.set 2415 1,
        raw.set 2417 0, raw.set 2419 81, raw.set 32 0 |>.set 33 0 |>.set 34 0] do
      if (Sign44.parseSig broken).isSome then
        throw (IO.userError "Accepted malformed ML-DSA-44 fields")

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

/-- Check the fixed scans at the last full draw and first short draw.
    The third challenge case fills its last position on byte 248. -/
def sampling65 : IO Unit := do
  for i in List.finRange 33 do
    let d := Wide.source i
    let cut := 2^32 / d * d
    for skips in [45,46] do
      let buffer : Bytes 5300 := fun j =>
        let k := j.val/4
        let n := if k < skips then cut else if k = skips then cut-1
          else (2654435761*k) % cut
        Fin.ofNat 256 (n / 256^(j.val%4))
      let words := Reference.InputWords.read (n := 1325) buffer
      let result := Reference.ScanArray.sample 1280 45 d (List.ofFn words)
      let bytes : List Byte := match result with
        | none => [0]
        | some xs => 1 :: xs.flatMap fun a =>
            (List.range 3).map fun k => Fin.ofNat 256 (a / 256^k)
      IO.println s!"mask65 {code i} {hex bytes}"
  for n in [0,1,2,3] do
    let tape : Stream.Tape := fun k =>
      if k < 8 then 165 else if n = 0 then 0 else if n = 1 then 255 else if n = 2 then
        (if k < 207 then 255 else Fin.ofNat 256 k) else pattern (k-8)
    match Reference.BallArray.sample 49 207 tape with
    | none => IO.println s!"ball65 {n} 00"
    | some c =>
      let coeffs : List Byte := (List.finRange 256).map fun j =>
        if (c j).val = 8380416 then 255 else Fin.ofNat 256 (c j).val
      IO.println s!"ball65 {n} {hex (1 :: coeffs)}"

/-- Only canonical SHAKE256 commitments select a new 32-byte prefix.
    The source stays fixed elsewhere and after the prefix. -/
def checkSource44 (pk req : List Byte) : IO Unit := do
  let src : Wire.Source := fun _ i => pattern i
  let table : Sign44.Oracle := fun _ i => Fin.ofNat 256 (101+i.val)
  let routed := Sign44.Security.supply src table
  if !Sign44.Security.active (false,req) then throw (IO.userError "Inactive commitment")
  for n in [0,1,31,32,33,64] do
    let got := List.ofFn (Stream.first n (routed (false,req)))
    let expected := (List.range n).map fun j =>
      if j < 32 then Fin.ofNat 256 (101+j) else pattern j
    if got != expected then throw (IO.userError "Inconsistent hash prefix")
  for wrong in [(true,req),(false,req.drop 1),(false,req ++ [0]),
      (false,req.set 64 44),(false,req.set 831 255),(false,pk),(false,[])] do
    if Sign44.Security.active wrong || routed wrong 0 != pattern 0 then
      throw (IO.userError "Noncanonical source address")
  for i in List.finRange 33 do
    let bytes := List.ofFn (data 64) ++ [0,0] ++ Sign44.framed i (data (Codec44.capacity i))
    if Sign44.Security.active (false,bytes) then throw (IO.userError "Frame and commitment overlap")

/-- A two-byte little-endian example exercises shared bytes, the high
    zero digit, the largest possible input and an out-of-range carry. -/
def checkLoops : IO Unit := do
  let all : Bytes 2 := fun _ => 255
  let (rest,x) := Reference.Radix.encode (k := 10) (by decide) all 6
  if List.ofFn x != [5,3,5,5,6,0] || List.ofFn rest != [0,0] then
    throw (IO.userError "Incorrect radix division")
  if (Reference.Radix.decode 2 x).map List.ofFn != some [255,255] then
    throw (IO.userError "Incorrect radix reconstruction")
  let over : PointMass.Tuple 6 10 := fun i => if i.val = 0 then 6 else x i
  if (Reference.Radix.decode 2 over).isSome then throw (IO.userError "Overflow accepted")
  let digs : PointMass.Tuple 4 64 := fun i => [43,0,1,42].getD i.val 0
  let bytes := Reference.Bits.pack (bits := 6) 3 digs
  for i in List.finRange 4 do
    if Reference.Bits.field (Reference.Bits.read bytes) (i.val*6) 6 != (digs i).val then
      throw (IO.userError "Shared byte overwritten")

def main (packets : List String) : IO Unit := do
  checkLoops
  sampling44
  sampling65
  for path in packets do
    let raw := (← IO.FS.readBinFile path).toList.map UInt8.toFin
    let t :: sig := raw | throw (IO.userError "Empty packet")
    if sig.length = 2420 then
      checkCanonical44 sig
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
    testSignature44 i
  let pk := Sign44.pkBytes (data 32) (fun i => Fin.ofNat 1024 (73*i.val+19))
  let req := Sign44.inputBytes (data 64,fun i => Fin.ofNat 44 (5*i.val+3))
  checkSource44 pk req
  IO.println s!"key44 256 {hex pk}"
  IO.println s!"challenge44 256 {hex req}"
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
