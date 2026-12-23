import OutputPatchValidate

/-! Observations on small lists of repairs, and on a field which earlier repairs touch. -/
open Aeneas Aeneas.Std Result bald_output_patch_validate
namespace PatchValidateCases

abbrev Write := bald_input_cache_patch.FieldWrite

theorem room {T : Type} (l : List T) (h : l.length ≤ 3) : l.length ≤ Std.Usize.max := by scalar_tac

def code (offset : Std.U64) (width : Std.U8) (value : Std.U64) : Write := { output_offset := offset, width := width, value := value, target := .Section }

/-- The rows made of two repairs in a file of 24 bytes with sections 1..12 and 12..24, or none if refused. -/
def admits (w v : Write) (expected : Option (List (Nat × Nat))) : Bool :=
  match (checked_writes false 24#usize (.from [w,v] (room _ (by simp))) false (.from [(1#usize,12#usize),(12#usize,24#usize)] (room _ (by simp)))).match with
  | .ok (.Ok rows) => some (rows.val.map fun r => (r.output.start.val,r.output.end.val)) == expected
  | .ok (.Err _) => expected.isNone
  | _ => false

/-- A repair across two sections. -/
def PUB1 : Bool := admits (code 10#u64 4#u8 0#u64) (code 2#u64 1#u8 0#u64) none

def RepairWide : Bool := admits (code 2#u64 9#u8 0#u64) (code 14#u64 1#u8 0#u64) none

/-- One place, two values. -/
def RepairValues : Bool := admits (code 2#u64 4#u8 1#u64) (code 2#u64 4#u8 2#u64) none

/-- Neighbours, given in reverse. -/
def RepairTouch : Bool := admits (code 4#u64 2#u8 1#u64) (code 2#u64 2#u8 2#u64) (some [(2,4),(4,6)])

def original (start stop : Std.Usize) (value : Std.U64) : ValidatedWrite := ⟨⟨start,stop⟩,core.num.U64.to_le_bytes value⟩

/-- The field at 2..6 of ten zero bytes, before two earlier repairs. -/
def field (w v : ValidatedWrite) (expected : List Nat) : Bool :=
  match (original_field (.from (List.replicate 10 0#u8) (by rw [List.length_replicate]; scalar_tac)) ⟨2#usize,6#usize⟩ (.from [w,v] (room _ (by simp)))
      (Array.repeat 8#usize 0#u8)).match with
  | .ok (some s,_) => s.val.map (·.val) == expected
  | _ => false

/-- One original holds the whole field. -/
def FieldCovered : Bool := field (original 1#usize 7#usize 0x060504030201#u64) (original 7#usize 8#usize 9#u64) [2,3,4,5]

/-- One original starts before the field. -/
def FieldHead : Bool := field (original 1#usize 4#usize 0x030201#u64) (original 7#usize 8#usize 9#u64) [2,3,0,0]

/-- One original at each end. -/
def FieldBoth : Bool := field (original 1#usize 3#usize 0x0201#u64) (original 5#usize 7#usize 0x0403#u64) [2,0,0,3]

end PatchValidateCases
