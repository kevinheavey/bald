import GcUnwind

/-! Section 2 and 3 describe section 1, and section 4 describes section 2. Section 5 describes none. -/
open Aeneas Aeneas.Std Result bald_gc_unwind
namespace OwnedSectionsCases

private def header (flags : Std.U64) (link : Std.U32) : bald_elf_abi.Shdr :=
  ⟨0#u32,1#u32,flags,0#u64,0#u64,0#u64,link,0#u32,1#u64,0#u64⟩

private def sections : Slice bald_elf_abi.Shdr :=
  .from [header 0#u64 0#u32,header 2#u64 0#u32,header 130#u64 1#u32,header 130#u64 1#u32,header 130#u64 2#u32,header 130#u64 0#u32]
    (by simp; scalar_tac)

/-- The records, as section, start and length, and the list that they divide. -/
def OwnedRuns : Option (List (Nat × Nat × Nat) × List Nat) :=
  match (ArmedFdeGroup.add_all ⟨.from [] (by simp),.from [] (by simp)⟩ 7#u32 sections).match with
  | .ok group => some (group.fdes.val.map fun f => (f.func.section.val,f.lsda_start.val,f.lsda_len.val),
      group.lsdas.val.map (·.section.val))
  | _ => none
def OwnerOfNone := OwnedRuns

end OwnedSectionsCases
