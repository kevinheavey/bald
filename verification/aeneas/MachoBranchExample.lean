import MachoBranch

/-! An ARM call that turns to Thumb code, and a Thumb jump to an import. -/
open Aeneas Aeneas.Std Result bald_macho_arm
namespace MachoBranchExample
open MachoBranch

/-- `bl` to ARM code 8 bytes on becomes `blx` to Thumb code 6 bytes on, and Bald reads that offset back. -/
theorem turned : ∃ op v d, branch_opcode 0xeb000002#u32 false true = ok (some op) ∧ arm_set_branch_disp op false true 6#i128 = ok (some v) ∧
    decode false v.bv = some ⟨true,true,14,6⟩ ∧ arm_branch_disp v false = ok d ∧ d.val = 6 := by
  obtain ⟨op,run,may,then_⟩ := retarget 0xeb000002#u32 false true ⟨true,false,14,8⟩ rfl 6#i128
  obtain ⟨o,rfl⟩ := Option.isSome_iff_exists.mp (may.mpr (.inr ⟨rfl,rfl⟩))
  obtain ⟨r,run',holds,means⟩ := then_ o rfl
  obtain ⟨v,rfl⟩ := Option.isSome_iff_exists.mp (holds.mpr (by decide))
  obtain ⟨d,run'',is⟩ := read v false _ (means v rfl)
  exact ⟨o,v,d,run,run',means v rfl,run'',is⟩

/-- `b.w` can't change to ARM code, so it goes to the veneer at 0x9000. `bl` goes to the stub at 0x8000. -/
theorem entered : import_entry (T0 := Std.U64) ⟨fun veneer _ => ok (some veneer)⟩ 0xb800f000#u32 true 0x8000#u64 0x9000#u64 = ok (some 0x9000#u64,true) ∧
    import_entry (T0 := Std.U64) ⟨fun veneer _ => ok (some veneer)⟩ 0xf800f000#u32 true 0x8000#u64 0x9000#u64 = ok (some 0x8000#u64,false) :=
  ⟨(imported _ 0xb800f000#u32 true ⟨false,true,14,0⟩ rfl _ _).trans (by simp),(imported _ 0xf800f000#u32 true ⟨true,true,14,0⟩ rfl _ _).trans (by simp)⟩

#print axioms turned
#print axioms entered

end MachoBranchExample
