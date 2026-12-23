import RelocRecords

/-! Records with a type at and past the 12-bit limit, and both ends of a compact table. -/
open Aeneas Aeneas.Std Result bald_reloc_records
namespace RelocViewsCases

def compact (info : Std.U64) : Option (Option CompactRela) :=
  match (CompactRela.encode { r_offset := 8#u64, r_info := info, r_addend := (-4)#i64 }).match with
  | .ok o => some o
  | _ => none

/-- Type 0x1000 does not fit. -/
def CompactKind := (compact 0x100001000#u64).map Option.isSome

/-- Symbol 1, type 7. -/
def CompactSymbol := match compact 0x100000007#u64 with
  | some (some c) => match (CompactRela.decode c).match with
    | .ok r => some (r.r_offset.val,r.r_info.val,r.r_addend.val)
    | _ => none
  | _ => none

def table : Relocations := .Compact (.from [⟨0#u32,0#i32,1#u32⟩,⟨4#u32,0#i32,2#u32⟩,⟨8#u32,0#i32,3#u32⟩] (by simp; scalar_tac))

/-- The offset of the last record. -/
def RelocBack := match (Relocations.iter table).match with
  | .ok i => match (iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorRela.next_back i).match with
    | .ok (o,_) => o.map fun (r : bald_elf_abi.Rela) => r.r_offset.val
    | _ => none
  | _ => none

end RelocViewsCases
