import AndroidRelocs

/-! Two packed Android relocations, and a word of their encoding. -/
open Aeneas Aeneas.Std Result bald_android_relocs
namespace PackedRelocsCases

/-- Two 32-bit records with addends. The second has a lower address and no addend. -/
def packed : Option (List Nat) :=
  let raw : Slice Std.U8 := .from [9#u8,0#u8,0#u8,0#u8,5#u8,0#u8,0#u8,0#u8,3#u8,0#u8,0#u8,0#u8,
    8#u8,0#u8,0#u8,0#u8,6#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by scalar_tac)
  match (encode raw false true).match with
  | .ok (.Ok out) => some (out.val.map (·.val))
  | _ => none

/-- Two short numbers, one of two bytes, and the start of another, after nine bytes of a long one. -/
def scanned (first : Std.U8) : Option (Option (Nat × Nat)) :=
  match (scan_word (Array.make 8#usize [first,1#u8,2#u8,0x80#u8,1#u8,3#u8,0x80#u8,0x80#u8]) 9#usize).match with
  | .ok r => some (r.map fun (n,left) => (n.val,left.val))
  | _ => none

def ApsAddend := packed
def ApsOffset := packed
def ApsTenth := scanned 1#u8
def ApsTail := scanned 127#u8

end PackedRelocsCases
