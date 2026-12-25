import ElfReplaceHeaders

/-! Code from 0x100 to 0x110 and data from there. -/
open Aeneas Aeneas.Std Result bald_elf_replace_headers
namespace HolderCases

def part (address size : Std.U64) : bald_elf_replace_elf.Section :=
  ⟨0#u32,1#u32,2#u64,address,0#u64,size,0#u32,0#u32,1#u64,0#u64⟩

/-- The section of an address. -/
def at_ (address : Std.U64) : Option Nat :=
  let none_ : bald_elf_replace_spans.cursor.Area := ⟨0#u64,0#u64,0#u64,0#u64⟩
  match (holder (.from [part 256#u64 16#u64,part 272#u64 16#u64] (by simp; scalar_tac))
    (Array.make 4#usize [(0#u64,0#u64,0#u32),(0#u64,0#u64,0#u32),(0#u64,0#u64,0#u32),(0#u64,0#u64,0#u32)])
    (Array.make 2#usize [none_,none_]) address).match with
  | .ok i => some i.val
  | _ => none

/-- The first byte of the data, which is also the end of the code. -/
def HolderNext := at_ 272#u64
/-- The end of the data. -/
def HolderEnd := at_ 288#u64

/-- The address and the offset of the code after it moved from 0x100 to 0x300, at 7 in the file. -/
def NewPlace : Option (List (Nat × Nat)) :=
  match (settle (.from [part 256#u64 16#u64] (by simp; scalar_tac)) (.from [(0#usize,768#u64,7#u64,16#u64)] (by simp; scalar_tac))).match with
  | .ok s => some (s.val.map fun s => (s.addr.val,s.offset.val))
  | _ => none

end HolderCases
