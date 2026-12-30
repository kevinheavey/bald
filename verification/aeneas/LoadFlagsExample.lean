import LoadFlags

/-! A 64-bit load configuration of 96 bytes behind eight others. -/
open Aeneas Aeneas.Std Result bald_pe_write_headers
open HeaderStore LoadFlags
namespace LoadFlagsExample

def file : Slice Std.U8 := .from (List.replicate 8 0#u8 ++ [96#u8,0#u8,0#u8,0#u8] ++ List.replicate 92 0#u8) (by simp; scalar_tac)

/-- `/DEPENDENTLOADFLAG:0x800` goes to the offset 0x4e there. -/
theorem stored : ∃ r, write_dependent_load_flags file (some 8#usize) ⟨⟨0x800#u16,by decide⟩⟩ false = ok (none,r) ∧ Adds 8 [(0x4e,2,0x800)] file r := by
  obtain ⟨w,r,run,use,_⟩ := flags_exact file (some 8#usize) ⟨⟨0x800#u16,by decide⟩⟩ false (fun a h => by cases h; scalar_tac)
  obtain ⟨rfl,adds⟩ := use ⟨by simp [file,reach],by simp only [file,reach,Slice.from_val]; decide⟩
  exact ⟨r,run,adds⟩

#print axioms stored
end LoadFlagsExample
