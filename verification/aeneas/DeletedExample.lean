import SectionExample
import ApplyMerged
import ApplyDeferred
import ForeignFields

/-! A branch over a jump that Bald deleted, the state of a section that `Section::new` makes, and a record that Bald refuses. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace DeletedExample
open FieldsExample

/-- Foreign values without content, but for the bytes that Bald deleted from this section: those of the jump from 6 on. -/
inductive Cut
local instance (priority := high) : Foreign Cut := by constructor <;> exact Unit
local instance (priority := high) : ForeignCalls Cut := by
  constructor
  foreign_fn bald_layout_placement.SectionDels.erased => fun _ at_ => ok (decide (6 ≤ at_.val ∧ at_.val < 11))
  foreign_fn bald_layout_placement.Deletions.is_empty => fun _ => ok true
  foreign_fn bald_layout_placement.Deletions.section => fun _ _ => ok none
  foreign_fn bald_folded_sections.FoldedSections.is_empty => fun _ => ok true
  foreign_fn bald_output_apply_routing.tls.DtpRelocations.new => fun _ => ok ()
  foreign_fn bald_output_apply_routing.discarded.tombstone => fun _ _ _ _ => ok none
  foreign_fn bald_output_apply_x86_64_errors.located_reloc_err => fun _ _ _ _ _ _ => ok ()
  foreign_fn bald_output_apply_errors.reloc_err => fun _ _ _ _ => ok ()
  all_goals intros; exact fail .panic

/-- `je next`, `jmp far`, and `next: ret`. Without the jump, it is `jne far`. -/
def code : Slice Std.U8 := .from [0x0f#u8,0x84#u8,5#u8,0#u8,0#u8,0#u8,0xe9#u8,0#u8,0#u8,0#u8,0#u8,0xc3#u8] (by simp; scalar_tac)
theorem code_ : code.val = [0x0f#u8,0x84#u8,5#u8,0#u8,0#u8,0#u8,0xe9#u8,0#u8,0#u8,0#u8,0#u8,0xc3#u8] := Slice.from_val _ _

/-- The two records: `next` is symbol 1, and `far` symbol 2. -/
def first : bald_elf_abi.Rela := ⟨2#u64,0x100000004#u64,(-4)#i64⟩
def second : bald_elf_abi.Rela := ⟨7#u64,0x200000004#u64,(-4)#i64⟩
noncomputable def cut : Section (σ := Cut) := {(by fill : Section (σ := Cut)) with
  first_edit := 2#u64, deletions := some (), jump_flip := some ⟨2#u64,second.r_info,second.r_addend⟩}
def lookups : Lookups Unit := {merges := fun _ _ => ok false, merged := fun _ _ _ => fail .panic, twin := fun _ _ _ => fail .panic}

/-- **The branch turns round and gets the target of the jump, whose own record does nothing.** -/
theorem jump_deleted (I d : Bool) : (∃ u : Slice Std.U8, u.val = [0x0f#u8,0x85#u8,5#u8,0#u8,0#u8,0#u8,0xe9#u8,0#u8,0#u8,0#u8,0#u8,0xc3#u8] ∧
      row.Section.row false false I lookups cut () d code first = row.Section.general false false I lookups cut () d u {first with r_info := second.r_info, r_addend := second.r_addend}) ∧
    row.Section.row false false I lookups cut () d code second = ok (.Ok false,(),d,code) := by
  constructor
  · obtain ⟨u,is,run⟩ := Apply.row_flipped (M := false) (look := lookups) (S := cut) (l := ()) (r := first) (s := code) false I d (f := ⟨2#u64,second.r_info,second.r_addend⟩) (by simp [cut,first])
      (.inr ⟨(),rfl,by rfl⟩) rfl rfl (at_ := 1) (by simp [first]; cases System.Platform.numBits_eq <;> simp_all) (by rw [code_]; decide)
    refine ⟨u,is.trans ?_,run⟩
    simp only [code_]
    decide +kernel
  · exact Apply.row_erased (M := false) (look := lookups) (S := cut) (l := ()) (r := second) (s := code) false I d (x := ()) (by simp [cut,second]) rfl (by rfl)

/-! ## The state of a section -/

/-- An object with one section, whose symbols are the null symbol and `far`. -/
noncomputable def object : bald_input_types.ObjectFile (σ := Cut) := {(by fill : bald_input_types.ObjectFile (σ := Cut)) with sections := .from [by fill,by fill] (by simp; scalar_tac)}
noncomputable def job : bald_output_apply_types.Job := {(by fill : bald_output_apply_types.Job) with «section» := ⟨0#u32,1#u32⟩}
def values : Slice Std.U64 := .from [0#u64,0x401000#u64] (by simp; scalar_tac)
def flags : Slice Std.U8 := .from [0#u8,0#u8] (by simp; scalar_tac)
noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Cut) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Cut)) with
  arch := .X86_64, shared := false, pie := false, lld := false, unapplied := none, dynamic := none, branch_routes := none
  values := .from [values] (by simp; scalar_tac), symbol_flags := .from [flags] (by simp; scalar_tac)}

/-- **What `Section::new` makes of the tables** is the state of a section of a static program. -/
theorem state_settled : ∃ S, Section.new false false job object (by fill : bald_resolve_types.Resolution (σ := Cut)) layout code 0#usize = ok S ∧
    Apply.Settled S ∧ S.values = values := by
  obtain ⟨S,run,settled,_,_,_,values,_⟩ := Apply.new_settled false job object (by fill : bald_resolve_types.Resolution (σ := Cut)) layout code 0#usize
    (values := values) (flags := flags) {
      shared := rfl
      pie := rfl
      gnu := rfl
      unapplied := rfl
      alone := rfl
      routes := rfl
      whole := by rfl
      kept := by rfl
      flip := by rfl
      header := by simp [job,object,Slice.from_val]
      has_values := by simp [layout,Slice.from_val,job]
      has_flags := by simp [layout,Slice.from_val,job]
      guard := by simp [values,flags,Slice.from_val]
      folded := ⟨_,rfl⟩
      dtp := ⟨_,rfl⟩
      tombstone := ⟨_,rfl⟩ }
  exact ⟨S,run,settled,values⟩

/-! ## A symbol that nothing defines -/

/-- A record of type 0, and a branch to symbol 1, which another file should have defined. -/
def none_ : bald_elf_abi.Rela := ⟨0#u64,0#u64,0#i64⟩
def records : bald_reloc_records.Relocations := .Full (.from [none_,first] (by simp; scalar_tac))
noncomputable def open_ : Section (σ := Cut) := {(by fill : Section (σ := Cut)) with
  layout := {layout with lld := true}, first_edit := 12#u64, values := values, symbol_flags := .from [0#u8,8#u8] (by simp; scalar_tac)}

theorem at_ (i : Std.Usize) (h : i.val < 2) : bald_reloc_records.Relocations.at records i = ok ([none_,first][i.val]'h) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) (.from [none_,first] (by simp; scalar_tac)) i = ok (some ([none_,first][i.val]'h)) := by
    simp [core.slice.Slice.get,core.slice.index.Usize.get,h]
  simp only [bald_reloc_records.Relocations.at,records,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,bind_ok]
  rfl

/-- **Bald refuses the section.** -/
theorem open_refused : ∃ e l u, run false false false lookups open_ () code records 0#usize 2#usize = ok (.Err e,l,u) := by
  have quiet : Apply.Record open_ none_ 0#u32 0#u32 0#usize := SectionExample.record_of rfl (by decide) (by decide)
  have branch : Apply.Record open_ first 4#u32 1#u32 2#usize := SectionExample.record_of rfl (by decide) (by decide)
  have size : code.val.length = 12 := by rw [code_]; rfl
  refine Apply.section_deferred (M := false) (look := lookups) (S := open_) (L := Unit) (r := first) (t := 4#u32) (n := 1#u32) (k := 2#usize) false ⟨fun _ _ _ _ _ _ => ⟨(),rfl⟩,fun _ _ _ _ => ⟨(),rfl⟩⟩
    (by simp [open_,values,Slice.from_val]) records 0#usize 2#usize (rs := [none_]) (xs := []) (l := ()) (l' := ()) code (.skip ⟨?_,⟨0#u32,quiet.symbol,.inl rfl⟩,?_,.inl (by decide)⟩ .nil) nofun
    ⟨branch,by simp [bald_elf_types.R_X86_64_NONE],by simp [open_,values,Slice.from_val],rfl,⟨8#u8,by simp [open_,Slice.from_val],by decide +kernel⟩,rfl,.inl (by decide)⟩ (by rw [size]; decide) (by decide) ?_ ?_ ?_
  · rw [quiet.type]; simp [bald_elf_types.R_X86_64_NONE]
  · rw [quiet.offset,size]; decide
  · intro j h i is
    obtain rfl : j = 0 := by simpa using h
    have zero : i.val = 0 := by simpa using is
    rw [at_ i (by omega)]; simp [zero]
  · intro i is
    have one : i.val = 1 := by simpa using is
    rw [at_ i (by omega)]; simp [one]
  · unfold Apply.Roomy; rw [size]; scalar_tac

#print axioms jump_deleted
#print axioms open_refused
#print axioms state_settled
end DeletedExample
