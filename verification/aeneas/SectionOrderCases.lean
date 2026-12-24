import LayoutBuiltinOrder

/-! LLD's order of a section without memory and `.text`. -/
open Aeneas Aeneas.Std Result
open bald_layout_builtin_order
open bald_layout_merge_types (OutputSection OutputSectionId)
namespace SectionOrderCases

private instance : Foreign Unit := ⟨fun _ => fail .undef,fun _ => fail .undef⟩

private def part (word : Slice Std.U8) (flags : Std.U64) (rank : Std.U16) : OutputSection :=
  ⟨word,flags,1#u32,none,1#u64,0#u64,0#u64,0#u64,0#u64,0#u64,rank,0#u16,0#u8,true,0#u8,0#u8⟩

def MemoryFirst : Option (List Nat) :=
  let word := (Array.make 1#usize [46#u8]).to_slice
  let parts := (Array.make 2#usize [part word 0#u64 100#u16,part word 6#u64 22#u16]).to_slice
  match (sort true parts (Array.make 2#usize [0#u32,1#u32]).to_slice none 62#u16).match with
  | .ok a => some (a.val.map (·.val))
  | _ => none

end SectionOrderCases
