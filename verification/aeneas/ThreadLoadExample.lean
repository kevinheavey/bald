import ThreadWritten
import ThreadProgram
import FieldsExample

/-! The assumptions of `ThreadWritten.initial_right` hold together: Bald changes the load of `ThreadProgram` as the file there has it, and the claim accepts the result. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace ThreadLoadExample
open SystemLink SystemLink.Meaning FieldsExample

/-- The section before the change. -/
def before : List Std.U8 := [0x48#u8,0x8b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8,0xc3#u8,0x90#u8,0x90#u8,0x90#u8,0x90#u8,0x90#u8,0x90#u8,0x90#u8,0x90#u8]
def section_ : Slice Std.U8 := .from before (by simp [before]; scalar_tac)

noncomputable def object : bald_input_types.ObjectFile := {(by fill : bald_input_types.ObjectFile) with first_global := 2#usize, elf32 := false}

/-- The load has its field at offset 3. The variable is at 0x4000c0, and the thread pointer belongs to 0x4000c8. -/
noncomputable def input : ApplyInput (σ := Unit) := {(by fill : ApplyInput (σ := Unit)) with
  layout := {layout with arch := .X86_64, shared := false, pie := false, lld := false}
  obj := object, src := section_, rela := {(by fill : bald_elf_abi.Rela) with r_offset := 3#u64}
  off := 3#usize, rtype := 22#u32, sym_idx := 1#usize, symbol := 0x4000c0#i64, addend := (-4)#i64, place := 0x4000b3#i64, thread_pointer := 0x4000c8#i64}

theorem flags : input.global_flags = ok none := by
  have none_ : Usize.checked_sub input.sym_idx input.obj.first_global = none := by
    have := Usize.checked_sub_bv_spec input.sym_idx input.obj.first_global
    cases e : Usize.checked_sub input.sym_idx input.obj.first_global with
    | none => rfl
    | some z => rw [e] at this; exact absurd this.1 (by simp [input,object])
  simp only [ApplyInput.global_flags,ApplyInput.global,none_,core.option.Try.branch,core.option.FromResidual.from_residual,lift,bind_ok,bind_tc_ok]

theorem was : section_.val = before := Slice.from_val _ _

/-- The variable belongs to the program, eight bytes before the thread pointer. -/
theorem local_ : Apply.Local section_ input (-8) := by
  obtain ⟨v,run,is⟩ := ThreadWritten.distance (i := input) (x := 0x4000c0) (p := 0x4000c8) rfl (by simp [Apply.Is,input]) (by simp [Apply.Is,input])
  refine ⟨rfl,?_,rfl,⟨v,run,is⟩,by decide⟩
  unfold tls.imported
  rw [flags,bind_ok]; rfl

/-- **The assumptions of `initial_right` hold together**, so the claim accepts the changed load in the file of `ThreadProgram`. -/
theorem thread_accepted : ∃ (c : Case) (t : Slice Std.U8), File.open c.bytes (some (0,0)) = .ok c.file ∧ tls.apply false section_ input .GotTpOffset = ok (.Ok false,t) ∧ c.bytes = ThreadProgram.bytes ∧
    ∃ a, c.access 0x4000b0 0 ThreadProgram.code ThreadProgram.relocation none none = some a ∧ a.ok = true := by
  obtain ⟨f,opened,own,all⟩ := ThreadProgram.opens
  obtain ⟨code,program,owns,more⟩ := ThreadProgram.there own all
  have src : input.src.val = before := was
  obtain ⟨t,run,is,right⟩ := ThreadWritten.initial_right (I := false) (s := section_) (i := input) (base := 0x4000b0) (d := ThreadProgram.code) (r := ThreadProgram.relocation) (f := ⟨3,[0x48,0xc7,0xc0,0,0,0,0],some 3⟩)
    { code := rfl, addend := rfl, offset := rfl, same := rfl, size := by rw [src]; rfl
      data := by
        have all : ∀ k < 16, some (Relr.Elf.bytes ThreadProgram.code.data k) = (before.map (·.val))[k]? := by decide +kernel
        intro k h
        have lt : k < 16 := by have := h; rw [src] at this; exact this
        have := all k lt
        rw [← src,List.getElem?_map,List.getElem?_eq_getElem h] at this
        exact Option.some.inj this
      place := by simp [Apply.Is,input,ThreadProgram.relocation], room := by rw [was]; decide }
    local_ rfl (.inl rfl) (by rw [src]; decide +kernel) (fun k _ _ => rfl) (by rw [src]; decide) (by decide)
  have bytes : t.val.map (·.val) = ThreadProgram.loaded := by rw [is,was]; decide +kernel
  obtain ⟨a,field,ok_,-⟩ := right (ThreadProgram.case f) 0 none none
    ⟨by rw [List.map_take,List.map_drop,bytes]; exact GotProgram.shorter code 7,more⟩ program owns
  exact ⟨ThreadProgram.case f,t,by rw [show (ThreadProgram.case f).bytes = f.bytes from rfl,own]; exact opened,run,own,a,field,ok_⟩

#print axioms thread_accepted
end ThreadLoadExample
