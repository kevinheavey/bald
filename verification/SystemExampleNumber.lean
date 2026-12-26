import SystemExampleWrites
import SparseNumber

/-! The file as one number. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SparseFile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

-- Assemble a candidate in write order, visiting each payload once. The kernel
-- still checks each block against the original byte-by-byte lookup.
private def pack (ws : List (Nat × ByteArray)) : Nat :=
  ws.foldr (fun (p, b) acc =>
    let lo := 8*p
    let hi := lo + 8*b.size
    let data := b.data.toList.foldr (fun c n => c.toNat + 256*n) 0
    acc % (1 <<< lo) + (data <<< lo) + ((acc >>> hi) <<< hi)) 0

private def pieces : {x : Nat × List (Nat × ByteArray) // own = paint x.1 x.2} := ⟨(_,_),rfl⟩
computed packedWrites : Nat := pack pieces.1.2

-- Specialize only the block computations emitted by numbered_file.
-- Its whole-file sum and the independent Same checks are unchanged.
open Lean Elab Command in
local elab_rules : command
  | `(computed $x:ident : Nat := part $i:num) => do
    let .lit (.natVal n) := (← getConstInfo ``packedWrites).value! | throwError "expected packed numeral"
    let v := (n >>> (512*i.getNat)) % 2^512
    let proof := mkIdent (x.getId.appendAfter "_is")
    let part := mkIdent `part
    elabCommand (← `(abbrev $x : Nat := $(quote v)
      theorem $proof : $part $i = $x := by decide +kernel))

numbered_file own 13096
end SystemExample
