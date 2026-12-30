import SectionBytes
import SectionPlan
import SectionHeaderCases

/-! The names and the headers of a file with one section and symbols, from the names to the bytes. -/
open Aeneas Aeneas.Std Result
open bald_output_section_headers SectionHeaderCases
namespace SectionBytesExample

/-- One section with an x86-64 machine, no relocations to keep and no tables for a loader. -/
def plain : TailLayout := layout [] (by simp)

theorem named : ∃ n, section_names plain.outsecs order true = ok n ∧ SectionNames.Named plain.outsecs.val order.val true n := by
  refine SectionNames.names plain.outsecs order true ?_ ?_
  · decide +kernel
  · decide +kernel

theorem returns : SectionRows.Returns Unit plain where
  dynamic := fun _ => ⟨_,rfl⟩
  relations := fun _ _ _ => ⟨_,rfl⟩

/-- **The end of the file**: the names, zeros up to the headers, and a header for each section. -/
theorem written : ∃ (plan : SectionHeaderPlan) (tail v : Slice Std.U8) (rows : List bald_elf_abi.Shdr),
    write (σ := Unit) tail 0x1010#u64 plain plan tables = ok (.Ok (),v) ∧ SectionRows.Table plain plan rows ∧
      v.val = tail.val.take (plan.shstrtab_off.val - 0x1010) ++ plan.shstrtab.val ++
        List.replicate (plan.shoff.val - plan.shstrtab_off.val - plan.shstrtab.val.length) 0#u8 ++ rows.flatMap SectionBytes.shdrBytes := by
  obtain ⟨n,_,names_⟩ := named
  have few : n.bytes.val.length ≤ 51 := names_.size
  obtain ⟨plan,_,off,placed⟩ := SectionPlan.planned n 0x1029#u64 1#u64 false (by simp; omega)
  have last : (0x1029#u64 : Std.U64).val = 0x1029 := rfl
  have entries : n.offsets.val.length = 1 := names_.outputs.length_eq.symm.trans rfl
  obtain ⟨sym,str,wide⟩ := names_.symtab
  have none_ : plan.symtab_shndx = none := by
    have : n.symtab_shndx = none := by simpa [order] using wide
    have := placed.names.2.2.1.trans this
    simpa using this
  have start := placed.adjacent none_
  obtain ⟨behind,near,_⟩ := placed.rows off
  have bytes_ : plan.shstrtab.val.length ≤ 51 := by rw [placed.bytes]; exact few
  let tail : Slice Std.U8 := .from (List.replicate (plan.shoff.val-0x1010+64*5) 7#u8) (by rw [List.length_replicate]; scalar_tac)
  have long : tail.val.length = plan.shoff.val-0x1010+64*5 := by simp [tail]
  obtain ⟨v,rows,run,table,is⟩ := SectionBytes.wrote (σ := Unit) tail 0x1010#u64 plain plan tables returns rfl (by rw [placed.offsets,entries]; rfl) (by decide +kernel) (by decide +kernel)
    (by simp [plain,layout]) (by rw [start]; decide) behind (by
      rw [long,placed.names.1,placed.names.2.1]
      simp [SectionRows.one,sym,str,none_,plain,layout,order])
  exact ⟨plan,tail,v,rows,run,table,is⟩

#print axioms named
#print axioms written
end SectionBytesExample
