import RefineRecovery

/-! Compare full public recovery event lists, including the values of
    single-byte accesses and the contents of provider input buffers.
    Blocks 1–5 denote input, signature, key, label and output. Block 6
    denotes the fixed capacity table indexed in uint16 elements. -/
open LatticePost LatticePost.Reference.CSource.Typed
open LatticePost.Reference.CSource.Recovery LatticePost.Reference.CSource.Refine

private def word (acc : ByteArray) (n : Nat) : ByteArray :=
  (acc.push n.toUInt8).push (n / 256).toUInt8

private def address (acc : ByteArray) (p : Addr) : ByteArray :=
  word (acc.push p.base.toNat.toUInt8) p.offset.toNat

private def item (acc : ByteArray) (tag : UInt8) (p : Addr) (n : Nat) :=
  word (address (acc.push tag) p) n

private def encode (acc : ByteArray) : Event → ByteArray
  | .lookup _ _ i v => item acc 7 ⟨6,i⟩ v
  | .load p v => item acc 1 p v.val
  | .store p v => item acc 2 p v.val
  | .fill p n => item acc 3 p n
  | .copy p q n => address (item acc 4 p n) q
  | .inspect p xs => xs.foldl (fun a v => a.push v.val.toUInt8) (item acc 5 p xs.length)
  | .cleanse p n => item acc 6 p n

def main (args : List String) : IO Unit := do
  for file in args do
    let raw ← IO.FS.readBinFile file
    let b : Nat → Nat := fun i => raw[i]!.toNat
    let w := fun i => b i + 256 * b (i+1)
    let m := if b 0 == 44 then Mode.small else Mode.large
    let e : Provider := ⟨b 3 != 0,b 4 != 0,(b 5 : Int)-1,fun _ _ _ _ => (b 6 : Int)-1⟩
    let ptr := fun (which block : Nat) => if b 2 == which then null else (⟨block,0⟩ : Addr)
    let x : Request := ⟨m,raw[1]!.toFin,⟨ptr 1 3,w 7⟩,⟨ptr 2 2,raw.size-11⟩,⟨ptr 3 5,w 9⟩⟩
    let a : Chunk := fun q =>
      if q.base == 2 then b (11 + q.offset.toNat)
      else if q.base == 4 then (((layout m).label[q.offset.toNat]?).getD 0).val
      else if q.base == 5 then 165 else 0
    let ops := trace x ⟨1,0⟩ ⟨4,0⟩ e a
    IO.FS.writeBinFile (file ++ ".lean.bin") (ops.foldl encode ByteArray.empty)
