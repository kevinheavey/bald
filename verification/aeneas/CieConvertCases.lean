import EhFrameRewrite

/-! Small unwind records whose absolute pointers become relative. -/
open Aeneas Aeneas.Std Result bald_eh_frame_rewrite
namespace CieConvertCases

/-- An expression, a location, an operand and a second location. -/
def program : List Std.U8 :=
  [0x10#u8,0x80#u8,3#u8,2#u8,1#u8,0#u8,1#u8,9#u8,9#u8,9#u8,9#u8,0x0e#u8,0x81#u8,2#u8,0#u8,1#u8,9#u8,9#u8,9#u8,9#u8]

def locations : Option (List Nat) :=
  match (cfi.offsets (.from program (by simp [program]; scalar_tac)) 0#usize 4#usize).match with
  | .ok (.Ok fields) => some (fields.val.map (·.val))
  | _ => none

def DRV4 := locations
def CfiBlock := locations

def converted (l : List Std.U8) (small : l.length ≤ 100 := by decide) : Option Cie :=
  match (convert (.from l (by scalar_tac)) 8#usize false).match with
  | .ok (.Ok c) => c
  | _ => none

/-- A version 4 `zR` record with native pointers. -/
def X93 := (converted [16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,4#u8,122#u8,82#u8,0#u8,8#u8,0#u8,1#u8,120#u8,16#u8,1#u8,0#u8,0#u8]).map fun c =>
  (c.encoding.val,some (c.record.bytes.val.map (·.val)))

/-- The data alignment takes ten bytes. -/
def CieAlignment := (converted [24#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,3#u8,122#u8,82#u8,0#u8,1#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,
  128#u8,128#u8,127#u8,16#u8,1#u8,0#u8]).map (·.encoding.val)

end CieConvertCases
