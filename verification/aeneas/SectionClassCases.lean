import SectionClass

/-! Names that GNU ld's own script keeps, and a few that it does not. -/
open Aeneas Aeneas.Std Result bald_section_class
namespace SectionClassCases

/-- .fini_array, .fini_array.1, .fini.x and .jcr, then .fini_array.1 with SHF_EXCLUDE and as a note. -/
def KeptNames : Option (List Bool) :=
  let array := [46#u8,102#u8,105#u8,110#u8,105#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8]
  [(array,1#u32,0#u64),(array ++ [46#u8,49#u8],1#u32,0#u64),([46#u8,102#u8,105#u8,110#u8,105#u8,46#u8,120#u8],1#u32,0#u64),
    ([46#u8,106#u8,99#u8,114#u8],1#u32,0#u64),(array,1#u32,2147483648#u64),([],7#u32,0#u64)].mapM fun (n,kind,flags) =>
    if h : n.length ≤ Std.Usize.max then
      match (keeps_pin (.from n h) ⟨0#u32,kind,flags,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩ false false).match with
      | .ok b => some b
      | _ => none
    else none

end SectionClassCases
