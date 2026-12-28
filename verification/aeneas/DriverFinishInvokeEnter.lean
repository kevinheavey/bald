import CommandFinish
import DriverFinishParse

/-! With the GNU default entry and no replacing script, enter requires
the entry name and never invokes either Rest callback. -/
namespace LinkReference.Equivalence.DriverFinishInvoke
open Aeneas Aeneas.Std Result bald_args bald_args_finish CommandFinish

variable {σ R : Type} [Foreign σ]

private theorem added_ok {d : bald_args_state.ElfDynamicState (σ := σ)}
    (undef : d.args.undefined.val = []) :
    ∃ dyn, added .DriverDefault d = ok dyn := by
  have bytes : ∃ w, bald_args_common.EntryPoint.as_bytes .DriverDefault = ok w := ⟨_,rfl⟩
  obtain ⟨w,read⟩ := bytes
  obtain ⟨n,made,_⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 w (fun _ _ => rfl))
  have copy : bald_script_name.Name.Insts.CoreConvertFromShared0SliceU8.from w = ok n := by
    unfold bald_script_name.Name.Insts.CoreConvertFromShared0SliceU8.from
    rw [made]
    exact bind_ok _ _
  obtain ⟨v,push,_⟩ := CommandInputs.push_ok d.args.undefined n (by rw [undef]; scalar_tac)
  simp [added,read,core.slice.Slice.is_empty,listed_exact,deref_val,undef,copy,push]
  split <;> exact ⟨_,rfl⟩

theorem enter_ok {I : Rest (σ := σ) R} {s : bald_args_state.ParseState (σ := σ)} {r : R}
    (mode : s.common.mode = .Gnu (.Executable false)) (entry : s.common.args.entry = .DriverDefault)
    (undef : s.elf_dynamic.args.undefined.val = []) (sections : s.script.script_sections = none) :
    ∃ dyn, bald_args_finish.enter I s DriverFinishParse.gnu r = ok ({s with elf_dynamic := dyn},r) := by
  obtain ⟨dyn,add⟩ := added_ok (d := s.elf_dynamic) undef
  refine ⟨dyn,?_⟩
  simp [bald_args_finish.enter,bald_args_output_mode.OutputMode.lld,mode,
    bald_args_common.EntryPoint.explicit,entry,bald_args_finish.replaced,sections,
    require_exact (c := s.common) s.elf_dynamic false false ⟨_,mode⟩,needs,requested,
    CommandOptions.partly,CommandAsked.isShared,add]

#print axioms enter_ok
end LinkReference.Equivalence.DriverFinishInvoke
