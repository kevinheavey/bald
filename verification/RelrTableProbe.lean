import RelrRustDecodeTablesMir
import RelrRustEditMir
import RelrRustEncodeMir
import RelrSparseMir

/-! Expected return values and entire staged queues for the two native
probes. Check failed operations too, including any writes left behind. -/
open Relr

private def showLog (xs : List Store.Write) :=
  String.join (xs.map fun r => s!" {r.offset} {r.bytes}")

private def wire (n : Nat) :=
  octets 8 n ++ octets 4 (if n < 10 then 8 else 6) ++ octets 4 (if n < 10 then 0 else 3)
    ++ octets 8 (2^64 - n - 1)

private def sparse (splitAt count : Nat) (same : Bool) (capacity : Nat) (xs : List Nat) : IO Unit := do
  let admit := Sparse.Mir.admitted (if same then 0 else 1, 384) (0, 384) count splitAt
  if count > 1000 then
    IO.println admit
  else if !admit then
    IO.println "-"
  else
    let some run := Sparse.Mir.stage (fun x => [1, 2, 4, 10].contains x)
        (fun x => x < 10) wire 384 capacity (List.range splitAt) (List.range' 10 (count - splitAt)) xs
      | throw (IO.userError "invalid donation")
    let status := match run.used with
      | none => "-"
      | some (size, n) => s!"{size} {n}"
    IO.println (status ++ showLog run.writes)

private def image : RustTables.Image where
  dynamic := some fun
    | 36 => some (256, 2^32 + 512)
    | 35 => some (272, 16)
    | _ => none
  offsetOf := fun a => if 2^32 ≤ a ∧ a < 2^32 + 640 then some (a - 2^32) else none
  span := fun atByte n => match atByte, n with
    | 512, 16 => some (serialize 8 false [2^32 + 576, 3])
    | 576, 8 => some (octets 8 (2^64 - 17))
    | 584, 8 => some (octets 8 1234)
    | _, _ => none

private def rows : List History.Record :=
  [⟨12, 2^64 - 7, true, 0⟩, ⟨13, 17, true, 0⟩, ⟨14, 23, true, 3⟩,
   ⟨16, 19, false, 0⟩, ⟨20, 99, true, 0⟩, ⟨300, 70, true, 0⟩]

private def readEdit : IO Unit := do
  for words in [[], [1], [0], [0x10203040, 7, 3, 16, 21], [0, 2^63 + 3, 1, 9],
      [2^64 - 8], [2^64 - 512, 1]] do
    let some answer := RustDecode.decodeMir (serialize 8 false words) | throw (IO.userError "decoder trapped")
    IO.println (answer.map toString |>.getD "-")
  let some (.found (addr, size) places) := RustTables.tableMir image | throw (IO.userError "table missing")
  IO.println s!"{addr} {size} {places}"
  let some rs := RustTables.relativesMir image 8 | throw (IO.userError "records missing")
  for r in rs do IO.println s!"{r.offset} {r.sym} {r.kind} {r.addend % (2^64)}"
  for asked in [false, true] do
    for incoming in [rows, rows.tail.take 3] do
      IO.println (!(asked && incoming.any RustEdit.Mir.packable))
  for (cap, bound) in [(64, 301), (8, 301), (64, 300)] do
    let enc := fun xs => (RustEncode.Mir.encode (fun ys => ys.mergeSort fun a b => decide (a ≤ b)) 8 xs).2
    let some run := RustEdit.Mir.rewrite enc 32 48 4096 256 cap [0,4,12] (· == 4) rows
        (fun x => if x < bound then some (x + 512) else none) [⟨9, [17]⟩]
      | throw (IO.userError "edit trapped")
    let status := run.remaining.map fun xs => toString (xs.map (·.site))
    IO.println (status.getD "-" ++ showLog run.writes)

def main (args : List String) : IO Unit := do
  match args with
  | ["read"] => readEdit
  | ["sparse"] =>
    sparse 6 6 true 512 [6]
    sparse 6 8 true 512 [6,7,8,9]
    sparse 6 8 true 512 [6,11]
    sparse 6 8 true 192 [6,7,8,9,11]
    sparse 6 8 true 512 []
    sparse 6 8 false 512 [6]
    sparse 7 6 true 512 [6]
    sparse 6 4102 true 100000 []
    sparse 6 4103 true 100000 []
  | _ => throw (IO.userError "expected read or sparse")
