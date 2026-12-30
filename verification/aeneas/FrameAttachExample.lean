import FramePreparedExample

/-! One step of `prepare` for the link of [FramePltWitness](FramePltWitness.lean): `attach_one` adds the record for `.plt`, which uses the header of the input. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh
open FramePltWitness
open FrameAdded (Plan Frames)
namespace FrameAttachExample

def plt : bald_layout_types.PltSections := { entries with code := 0#u32, header_size := 16#u64, entry_size := 16#u64 }
def code : Section_ := { empty with addr := 0x401000#u64, size := 64#u64 }
theorem index : SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index (layout none).outsecs plt.code = ok code := index_ (by simp [layout,plt,code])

theorem returns_ : ∃ eh', _root_.bald_output_apply_eh.bald_plt_unwind.attach_one inputs plt (layout none).outsecs (.X86_64,files,⟨false,false⟩) = ok (.Ok (),eh') ∧ eh'.fde_count.val = 2 := by
  obtain ⟨eh',ran,_,_,count⟩ := FramePreparedRuns.attached (eh := inputs) ⟨rfl,rfl,rfl,by decide⟩ (by decide) (by decide) (plt := plt) rfl index (by simp [code])
  exact ⟨eh',ran,count⟩

/-- It adds a plan for the 64 bytes of code, whose header is one of the input (`attached`). -/
theorem attached_example : ∃ (eh' : Frames (σ := Model)) (p : Plan) (cie : Option Std.U64),
    _root_.bald_output_apply_eh.bald_plt_unwind.attach_one inputs plt (layout none).outsecs (.X86_64,files,⟨false,false⟩) = ok (.Ok (),eh') ∧
    eh'.generated = some (FrameAdded.before p none) ∧ ∀ c ∈ cie, ∃ frag ∈ inputs.frags.val, frag.kind = .Cie 0#u32 ∧ c = frag.out_off := by
  obtain ⟨eh',ran,count⟩ := returns_
  rcases FrameAdded.attached (v := inputs.frags) rfl ran with ⟨rfl,_⟩ | ⟨_,_,_,_,p,cie,_,_,_,_,_,_,same,each⟩
  · exact absurd count (by decide)
  · refine ⟨eh',p,cie,ran,by rw [same]; rfl,fun c m => ?_⟩
    obtain ⟨frag,mem,kind,at_,_⟩ := each c m
    exact ⟨frag,mem,kind,at_⟩

/-- The same for the loop that looks for this header (`chosen`). -/
theorem chosen_example : ∃ (size : Std.U64) (n : Std.Usize) (q : Plan) (usual : Std.Array Std.U8 24#usize) (cie : Option Std.U64),
    _root_.bald_output_apply_eh.bald_plt_unwind.x86.standard (σ := Model) true false = ok usual ∧
    FrameAdded.Added (σ := Model) (FrameAdded.blank 48#u64 0#u32 64#u64 16#u64 false true) { split := true, header := true, ibt := true, bias := false } cie inputs.fde_count (size,n,q) ∧
    ∀ c ∈ cie, ∃ frag ∈ inputs.frags.val, frag.kind = .Cie 0#u32 ∧ c = frag.out_off := by
  obtain ⟨usual,std,is⟩ := PltRecord.standard_exact false
  obtain ⟨q,size,n,ran,_⟩ := FramePreparedRuns.round (i := inputs.input_type) (i1 := inputs.input_align_power) (a := inputs.frags) (i4 := inputs.base) (v := inputs.unsorted) (b := inputs.wide_hdr)
    (t := inputs.table) (o1 := inputs.generated) (i5 := inputs.input) (b1 := inputs.count_estimated) (b2 := inputs.header_implied) (o2 := some 1#u32) (i6 := 16#u64) (b3 := true) (size := inputs.size)
    (n := inputs.fde_count) (off := 48#u64) (code := 0#u32) (span := 64#u64) (by decide) (by decide) is
  obtain ⟨_,good⟩ := FrameAdded.chosen (eh := inputs) (files := files) (entries := { split := true, header := true, ibt := true, bias := false }) (lazy := some 1#u32) (header := 16#u64) rfl ran
  obtain ⟨cie,added,each⟩ := good rfl
  refine ⟨size,n,q,usual,cie,std,added,fun c m => ?_⟩
  obtain ⟨frag,mem,kind,at_,_⟩ := each c m
  exact ⟨frag,mem,kind,at_⟩

/-- Then the layout has one plan (`booked`). -/
theorem booked_example : ∃ (eh' : Frames (σ := Model)) (p : Plan), _root_.bald_output_apply_eh.bald_plt_unwind.attach_one inputs plt (layout none).outsecs (.X86_64,files,⟨false,false⟩) = ok (.Ok (),eh') ∧
    FrameBooked.Book files inputs.frags.val 48 inputs eh' [p] := by
  obtain ⟨eh',ran,count⟩ := returns_
  obtain ⟨ps,book,_⟩ := FrameBooked.booked linked_describe (FrameBooked.opened (files := files) (v := inputs.frags.val) (eh := inputs) rfl (by decide)) (v := inputs.frags) rfl rfl rfl (by decide) ran
  have one := book.count
  rw [count] at one
  match ps, one with
  | [p], _ => exact ⟨eh',p,ran,book⟩
  | [], one => exact absurd one (by decide)
  | _ :: _ :: _, one => simp only [List.length_cons] at one; have : inputs.fde_count.val = 1 := rfl; omega

/-- The relocation of the input at 32 is not one of the header (`quiet`). -/
theorem quiet_example : ∃ rows' : List bald_elf_abi.Rela, rows'.length = 1 ∧ ∀ y ∈ rows', ¬(0 ≤ y.r_offset.val ∧ y.r_offset.val < 24) := by
  obtain ⟨f,_⟩ := FrameRightsWitness.opens
  obtain ⟨j,none_⟩ := FramePreparedRuns.quiet
  obtain ⟨rows',reads,as_⟩ := (FramePreparedExample.sees f FramePreparedRuns.head).rows (n := 0#usize) (file := (by blank_)) (m := 0#usize) rfl rfl (by unfold Slice.index_usize files; simp) rfl rfl rfl rfl
  have one : rows'.length = 1 := by have := as_.length_eq; rw [FrameRightsWitness.data_] at this; exact this.symm
  obtain ⟨y,is⟩ := List.length_eq_one_iff.mp one
  have out := FrameReused.quiet reads none_ y (by rw [is]; exact List.mem_singleton_self y)
  exact ⟨rows',one,fun z m => by rw [is] at m; rw [List.mem_singleton.mp m]; exact out⟩

#print axioms attached_example
#print axioms chosen_example
#print axioms booked_example
#print axioms quiet_example
end FrameAttachExample
