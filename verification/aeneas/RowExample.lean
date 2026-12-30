import AccessExample
import ApplyMerged

/-! Theorems about one record of a section: a call through a descriptor, as Bald's loop finds it, and a load from the GOT, as the Lean linker changes it. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace RowExample
open SystemLink

/-- **The loop does what the dispatcher does**: the call of the descriptor in `AccessExample` becomes a `nop`. -/
theorem call_row (I d : Bool) : ∃ u : Slice Std.U8, row.Section.row false false I SectionExample.lookups AccessExample.bald () d AccessExample.section_ ⟨46#u64,0x200000023#u64,0#i64⟩ = ok (.Ok false,(),d,u) ∧
    u.val = AccessExample.before.setSlice! 46 (Apply.codes [0x66,0x90]) := by
  have size : AccessExample.section_.val.length = 64 := by rw [AccessExample.was]; exact AccessExample.long
  have known : Apply.Record AccessExample.bald ⟨46#u64,0x200000023#u64,0#i64⟩ 35#u32 2#u32 46#usize := SectionExample.record_of rfl (by decide) (by decide)
  have plain : Apply.Plain false SectionExample.lookups () AccessExample.bald ⟨46#u64,0x200000023#u64,0#i64⟩ 35#u32 2#u32 46#usize (UScalar.hcast .I64 0x4000f0#u64) 0#i64 :=
    Apply.settled_plain false AccessExample.settled known (by simp [bald_elf_types.R_X86_64_NONE]) (by rw [show AccessExample.bald.values.val = AccessExample.values from Slice.from_val _ _]; rfl) (by decide) rfl
      (f := bald_input_types.symbol_flags.TLS) (by rw [show AccessExample.bald.symbol_flags.val = AccessExample.flags from Slice.from_val _ _]; rfl) (by decide +kernel) (by decide +kernel)
  obtain ⟨u,run,is,_⟩ := AccessExample.called_right I size
  have big : Apply.Roomy AccessExample.section_ := by unfold Apply.Roomy; rw [size]; scalar_tac
  have run := (Steps.call_kind I (i := AccessExample.called) big (by rw [size]; decide) rfl).trans run
  exact ⟨u,Apply.row_applied false I d plain (by rw [size]; decide) (by simp [bald_elf_types.R_X86_64_64,bald_elf_types.R_X86_64_PC32,bald_elf_types.R_X86_64_PLT32]) run,by rw [is,AccessExample.was]⟩

/-- **Bald writes the `lea` that the Lean linker makes** of the load at offset 9 of `SectionProgram`, for a symbol that is 0x4010 further on. -/
theorem load_direct : ∃ (change : Lower.Change) (t : Slice Std.U8), Lower.direct SectionProgram.code SectionProgram.code.relocs[1]! = some change ∧ change.code = [0x8d] ∧
    got.relax SectionExample.section_ 12#usize (42#u32,.RelaxMovToLea) (false,false) (103#u8,false) (0x405000#i64,(-4)#i64,0x400fec#i64) = ok (true,t) ∧
    t.val = Apply.changed SectionExample.section_.val change 12 12 0x4010 := by
  have size : SectionExample.section_.val.length = 32 := by rw [SectionExample.was]; decide
  have made : ∃ change, Lower.direct SectionProgram.code SectionProgram.code.relocs[1]! = some change ∧ change.code = [0x8d] := by
    have code : (Lower.direct SectionProgram.code SectionProgram.code.relocs[1]!).map (·.code) = some [0x8d] := by decide +kernel
    exact Option.map_eq_some_iff.mp code
  obtain ⟨change,direct,code⟩ := made
  have written := Apply.direct_written SectionExample.section_ 12#usize 42#u32 false 103#u8 false 0x405000#i64 (-4)#i64 0x400fec#i64 direct (x := 0x4010) (by simp [Apply.Is]) (by decide +kernel) (by decide) (by rw [size]; decide)
  rcases written with ⟨_,t,run,is⟩ | ⟨other,_⟩ | ⟨other,_⟩
  · exact ⟨change,t,direct,code,run,is⟩
  · exact absurd (code.symm.trans other) (by decide)
  · exact absurd (code.symm.trans other) (by decide)

#print axioms call_row
#print axioms load_direct
end RowExample
