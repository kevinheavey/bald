import DriverRefusalJoined
import FoundReferences

/-! GNU section decisions. Only the header classifier, section named,
storage mode and disposition cross the foreign interface here. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalReturns
open bald_undefined_diagnose bald_undefined_collect DriverDiagLive
open bald_input_types (ObjectFile)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {σ : Type} [Foreign σ] [Calls σ]

structure HeaderCalls (d : bald_layout_bin_names.DebugOutput) (o : ObjectFile (σ := σ))
    (h : bald_elf_abi.Shdr) : Prop where
  irrelevant : ∃ b, bald_layout_bin_names.name_irrelevant_type (σ := σ) h.sh_type = ok b
  named : ∃ s, ObjectFile.section_name o h = ok s ∧
    (∃ kind, bald_layout_bin_names.section_disposition (σ := σ) h s d false = ok kind) ∧
    ∃ b, bald_input_storage.LinkStorage.lld_input_validation o.storage = ok b ∧
      bald_section_class.is_eh_frame (σ := σ) s b = ok false

theorem decisions {inputs : Inputs (σ := σ)} {o : ObjectFile (σ := σ)} {sec : Std.Usize}
    {h} (gnu : inputs.ld_lld = false) (atH : o.sections.val[sec.val]? = some h)
    (calls : HeaderCalls inputs.debug o h)
    (alloc : bald_elf_types.SHF_ALLOC (σ := σ) = ok 2#u64)
    (exclude : bald_elf_types.SHF_EXCLUDE (σ := σ) = ok 0x80000000#u64) :
    is_eh_frame o sec = ok false ∧ ∃ b, is_unallocated inputs none o sec = ok b := by
  obtain ⟨s,named,⟨kind,disp⟩,b,mode,plain⟩ := calls.named
  obtain ⟨skip,irrelevant⟩ := calls.irrelevant
  refine ⟨by simp [is_eh_frame,indexed atH,named,ObjectFile.is_eh_frame,mode,plain],?_⟩
  have stripped : ∃ b, is_stripped inputs o sec = ok b := by
    cases skip <;> cases kind <;> simp [is_stripped,indexed atH,irrelevant,named,gnu,disp]
  obtain ⟨bit,ran⟩ := stripped
  simp only [is_unallocated,indexed atH,exclude,alloc,lift,bind_ok,gnu,ran,Bool.false_eq_true,ite_false]
  split
  · exact ⟨_,rfl⟩
  · split
    · cases bit <;> exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

theorem discard (s : Slice (Option (alloc.vec.Vec Bool))) (file sec : Std.Usize) :
    ∃ b, is_discarded s file sec = ok b := by
  rcases h : s.val[file.val]? with _ | (_ | m) <;>
    simp [is_discarded,core.slice.Slice.get,core.slice.index.Usize.get,h,
      alloc.vec.Vec.deref,core.option.Option.copied,core.option.Option.unwrap_or]

#print axioms decisions
#print axioms discard
end LinkReference.Equivalence.DriverRefusalReturns
