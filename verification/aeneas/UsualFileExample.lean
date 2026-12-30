import UsualFile
import ProgramHeaderExample

/-! The headers of the PIE in ProgramHeaderExample, as Bald writes them with GNU ld's command line and as the claim's reader finds them. -/
open Aeneas Aeneas.Std Result
namespace UsualFileExample
open bald_output_program_headers HeaderRows HeaderBytes HeaderKinds

def moving : ElfHeaderLayout := { ProgramHeaderExample.pie with gnu_pie_executable := true }
theorem usual : Usual moving := { ProgramHeaderExample.usual with }
theorem same : total moving = 13 := ProgramHeaderExample.size

def empty : Slice Std.U8 := .from (List.replicate 0x1000 0#u8) (by rw [List.length_replicate]; scalar_tac)
theorem long : empty.val.length = 0x1000 := by simp only [empty,Slice.from_val,List.length_replicate]

/-- **All 13 rows**, in a file of 4 KB that can move. Its section table is at the end. -/
theorem found_moving : ∃ (v : Slice Std.U8) (rows : List bald_elf_abi.Phdr),
    write_elf_headers () empty moving 0xf00#u64 4#u64 = ok (.Ok (),v) ∧ rows.length = 13 ∧ (of 1 rows).length = 4 ∧ (of 2 rows).length = 1 ∧
    ∀ b : ByteArray, b.size = 0x1000 → HeaderRead.At b 0 v.val →
      ((SystemLink.View.programs b).map fun h => (SystemLink.View.mapped h,h.flags,h.align)) = rows.map LayoutHeaders.shown ∧ Relr.Elf.number b 16 2 = 3 := by
  have first : ∃ s ∈ moving.segments.val, s.vaddr = 0#u64 :=
    ⟨_,by rw [show moving.segments = ProgramHeaderExample.pie.segments from rfl,ProgramHeaderExample.segments]; exact List.mem_cons_self ..,rfl⟩
  obtain ⟨v,h,rows,run,is,good,kind,kinds,size⟩ := UsualFile.written usual ProgramHeaderExample.present () empty 0xf00#u64 4#u64 (by decide) (by decide) same.symm
    (by decide) (by decide) (by rw [long]; decide) fun _ => first
  refine ⟨v,rows,run,size,?_,?_,fun b large still => ?_⟩
  · rw [← kinds.loads.length_eq,show moving.segments = ProgramHeaderExample.pie.segments from rfl,ProgramHeaderExample.segments]; rfl
  · rw [kinds.dynamic.count]; rfl
  · rw [is] at still
    obtain ⟨⟨-,-,same⟩,type_,-⟩ := UsualFile.read_back rfl good kind size still.append.1 (by rw [large]; decide)
    exact ⟨same,type_⟩

#print axioms found_moving
end UsualFileExample
