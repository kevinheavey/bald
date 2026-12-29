import DriverRelaJoinPlaced

/-! Full-buffer replay for the active x86-64 writer, including distinct
owners with equal addresses, both endpoints of the negative i64 range,
and nonzero bytes on either side of the table. -/
namespace DriverRelaJoin.Controls
open Relr Relr.Dynamic DriverRelaCursor

private def raw : Nat → Option Address
  | 0 | 2 => some 0xffffffffffffffff
  | 1 => some 0x8000000000000000
  | 3 => some 7
  | _ => none

private def input (plt desc : Nat) : Inputs Nat :=
  ⟨[0,1,2,3],List.range plt,desc,13,0x5000⟩

private def replay (m : Mode) (d : Inputs Nat) (size : Nat) : Option ByteArray := do
  let rs ← d.keys.mapM raw
  let (ops,last) ← run m d.layout size (rs.map (·.val))
  let wire := Wire.run .X86_64 size d.layout.start (records d.igot rs)
  let view := fun (op : Writer.Copy) => (op.start,op.stop,op.bytes)
  guard (wire.error.isNone && last == d.tableEnd && wire.next == last &&
    wire.ops.map view == ops.map view)
  ByteStore.batch ⟨Array.replicate size 0xa5⟩ (Writer.stores ops)

#guard ((records 0 [0xffffffffffffffff,0x8000000000000000]).map (·.addend)) ==
  [-1,-9223372036854775808]
#guard (replay .checked (input 2 1) 180).isNone
#guard (replay .wrapping (input 2 1) 181).isSome
#guard (replay .checked {input 2 1 with keys := [0,4,3]} 2048).isNone
#guard (replay .checked (input 2 1) 182).any fun b =>
  Elf.bytes b 84 == 165 && Elf.bytes b 181 == 165 &&
  Tls.row b 85 0x5000 0 37 (2^64-1) && Tls.row b 109 0x5008 0 37 (2^63) &&
  Tls.row b 133 0x5010 0 37 (2^64-1) && Tls.row b 157 0x5018 0 37 7

private def digit (n : Nat) := Char.ofNat (if n < 10 then n+48 else n+87)

def buffers : IO Unit := do
  for desc in [:5] do
    for plt in [:4] do
      let d := input plt desc
      let some b := replay .checked d 2048 | throw (IO.userError "checked replay failed")
      let some w := replay .wrapping d 2048 | throw (IO.userError "wrapping replay failed")
      unless b.data == w.data do throw (IO.userError "cursor modes disagree")
      IO.println (String.ofList (b.data.toList.flatMap fun x => [digit (x.toNat/16),digit (x.toNat%16)]))

end DriverRelaJoin.Controls

def main : IO Unit := DriverRelaJoin.Controls.buffers
