import MachoRelocField

/-! One thread-local descriptor, whose variables' initial data is from 0x4000 to 0x4010. -/
open Aeneas Aeneas.Std Result bald_macho_reloc_field
namespace MachoDescriptorCases

/-- 0x4004 in the first and in the last word. -/
def record : Slice Std.U8 := Array.to_slice (Array.make 24#usize
  [4#u8,0x40#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8, 4#u8,0x40#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8, 4#u8,0x40#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8])

def word (k : Nat) : Option Nat := match (descriptor.offsets true record 0x4000#u64 0x4010#u64).match with
  | .ok (_,after) => some (((after.val.drop (8*k)).take 8).foldr (fun b n => b.val+256*n) 0)
  | _ => none

/-- The third word. -/
def MachoDescriptorWord := word 2
/-- What it becomes. -/
def MachoDescriptorOffset := word 2

end MachoDescriptorCases
