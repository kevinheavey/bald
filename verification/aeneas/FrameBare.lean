import FrameShipped

/-! Links that have no unwind records to write: `write_eh_frame` leaves the file as it is, and the reference accepts a file without an index. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh BaldStage LinkReference LinkReference.Frames Relr.Elf
open FrameSections (Image bytes)
open FrameShipped (Is)
namespace FrameBare
variable {ρ : Type} [_root_.bald_output_apply_types.Foreign ρ]
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Layout makes no `.eh_frame`, or an empty one without an index. -/
def Bare (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) : Prop := layout.sections = none ∨
  ∃ frame osec, layout.sections = some { frame, header := none } ∧
    SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index layout.outsecs frame = ok osec ∧ osec.size.val = 0

/-- **Without records, `write_eh_frame` succeeds and changes nothing.** -/
theorem unchanged {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out : Image}
    {files : Slice (bald_input_types.ObjectFile (σ := σ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} (bare : Bare layout) :
    write_eh_frame par cache preserve out files layout = ok (.Ok (),out) := by
  unfold write_eh_frame
  rcases bare with e | ⟨frame,osec,e,at_,size⟩
  · simp only [e]
  · have zero : osec.size = 0#u64 := UScalar.eq_of_val_eq (by simpa using size)
    simp only [e,at_,bind_ok,bald_layout_merge_types.OutputSection.is_nobits,core.option.Option.is_none,Option.isNone_none,zero]
    split <;> simp

/-- Stage 88 calls `write_eh_frame` for this link. -/
def Calls_ (s : Stages ρ) (p : BaldStage.Program ρ) (o : Sections) (a : Addresses) (par : bald_par.Par)
    (cache : bald_input_cache_state.CacheRecorder (σ := σ)) (preserve : Bool) (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) : Prop :=
  ∀ old, a.finish ≤ old.size → ∃ out : Image, Is old (bytes out) ∧
    (∀ new, s.rewrite p o a old = some new → ∃ image, write_eh_frame par cache preserve out files layout = ok (.Ok (),image) ∧ Is new (bytes image)) ∧
    ((∃ image, write_eh_frame par cache preserve out files layout = ok (.Ok (),image)) → (s.rewrite p o a old).isSome)

/-- The reference accepts a file without an index if no function is live. -/
theorem absent {x : Audit.Input} {l : LinkPlan.Layout} {b : ByteArray} (nothing : x.records = []) (bounded : Stripped.bounded b = true)
    (map_ : Relr.Mapping.layoutOk (segments b) b.size = true) (gone : (loads b).filter (·.segment.kind == 0x6474e550) = []) :
    Nonempty (Audit.Indexed x l b) := by
  refine ⟨⟨⟨[],[]⟩,none,?_,?_⟩⟩
  · unfold Stream.read
    rw [nothing,bounded,map_,gone]
    rfl
  · rw [nothing]
    exact ⟨by simp [LinkObjects.Unwind.Consistent],by simp⟩

/-- **`Writer` for a link that has no unwind records to write.** -/
theorem writer {s : Stages ρ} {files : CoreLink.Files} {args : List String} {d : Demand} {raw : List ByteArray} {m : Match} {p : BaldStage.Program ρ}
    {sizes : List Nat} {o : Sections} {a : Addresses} {t : Target} {g : Plan} {xs} (placed : Placed s files args d xs raw m p sizes o a t g)
    {par cache preserve inputs} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} (bare : Bare layout)
    (calls : Calls_ (σ := σ) s p o a par cache preserve inputs layout)
    (nothing : ∀ x, t.runtime = some x → d.index = true → x.records = []) (gone : d.index = true → a.index = none) :
    Nonempty (FrameClaims.Writer s d p o a t g) := by
  have same (old new : ByteArray) (big : a.finish ≤ old.size) (ran : s.rewrite p o a old = some new) : new = old := by
    obtain ⟨out,isOut,goes,_⟩ := calls old big
    obtain ⟨image,run,isImage⟩ := goes new ran
    obtain rfl : out = image := by simpa using (unchanged bare).symm.trans run
    have size := isImage.1.trans isOut.1.symm
    exact ByteArray.ext (Array.ext_getElem? fun k => isImage.same isOut size rfl)
  refine ⟨⟨[],by simp,by simp,fun old new big _ ran => ?_,fun old big _ => ?_,fun x h asked r hr => ?_,fun x h asked some_ => ?_,?_⟩⟩
  · obtain rfl := same old new big ran
    exact ⟨.done _,by simp⟩
  · obtain ⟨out,_,_,back⟩ := calls old big
    exact back ⟨out,unchanged bare⟩
  · rw [nothing x h asked] at hr; cases hr
  · exact absurd (nothing x h asked) some_
  · intro x h asked none_ old new big fresh ran b keeps table bounded small
    obtain rfl := same old new big ran
    refine absent none_ bounded (FrameMap.accepted (FrameStages.planned placed.addressed table (by rw [keeps.1]; exact big) small)) ?_
    have := table.index
    rw [gone asked] at this
    simpa using this

#print axioms unchanged
#print axioms absent
#print axioms writer
end FrameBare
