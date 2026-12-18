import Hardness.Tape
open ProofInfo ProofInfo.VM

def parseSymbol (c : Char) : IO (Fin 8) := do
  let some i := "><+-,.[]".toList.idxOf? c | throw (IO.userError "unexpected opcode")
  if h : i < 8 then return ⟨i,h⟩ else throw (IO.userError "opcode out of range")

def readHex (text : String) : IO Word := do
  let mut out := []
  let mut hi := 0
  let mut even := true
  for ch in text.toList do
    let some x := "0123456789abcdef".toList.idxOf? ch | throw (IO.userError "bad hex")
    if even then hi := x else out := UInt8.ofNat (16*hi+x) :: out
    even := !even
  unless even do throw (IO.userError "odd digits")
  return out.reverse

def main (args : List String) : IO Unit := do
  let [inp,table] := args | throw (IO.userError "expected input and witness paths")
  let data := (← IO.FS.readBinFile inp).data.toList
  let file ← IO.FS.Handle.mk table .read
  let mut n := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    let [hex,size,src] := line.trim.splitOn " " | throw (IO.userError "bad row")
    let q ← src.toList.mapM parseSymbol
    let w ← readHex hex
    let some b := size.toNat? | throw (IO.userError "bad price")
    let l := (compileOps q).length
    unless l ≤ b && b ≤ 45 do throw (IO.userError "cost out of range")
    let some (z,t) := execute data q (2^(b-l)) | throw (IO.userError "no halt")
    unless z == w && price l t == b && execute data q t == some (w,t) do
      throw (IO.userError s!"bad witness {src}")
    n := n+1
  IO.println s!"Lean VM checked {n} generators at the recorded prices"
  unless n == 12575 do throw (IO.userError "unexpected row count")
