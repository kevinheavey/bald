import LinkReferenceArchAuditProofs
import LinkReferencePropertyProofs

/-! The GNU property note of an audited image. The kernel turns on branch
target checks for a whole program from this note, so one input without
landing pads must be enough to clear the feature. -/
namespace LinkReference.Arch.Audit
open LinkObjects Relr.Elf Relr.Mapping

variable {p : InputPlan} {b : ByteArray} {stripped : Bool} {j : Job} {l : LinkPlan.Layout}

/-- The only property segment holds the properties merged from the selected
inputs. There is none when nothing remains of them. -/
theorem properties (ok : Arch.audit p b stripped = .ok (j,l)) :
    let found := (loads b).filter PropertyAudit.property
    (p.job.propertyRows = [] ∧ found = []) ∨
    ∃ h, found = [h] ∧ PropertyAudit.Valid b h p.job.options.sharedCode ∧
      LinkProperty.decode b h.segment.offset h.segment.filesz p.arch.machine = .ok p.job.propertyRows := by
  obtain ⟨_,_,next⟩ := bind_read ok
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨_,verified,_⟩ := bind_read next
  obtain ⟨span,note,_⟩ := bind_read verified
  cases span with
  | some s =>
    obtain ⟨h,only,rfl,valid,read⟩ := PropertyAudit.observed note
    exact .inr ⟨h,only,valid,read⟩
  | none =>
    refine .inl ?_
    unfold PropertyAudit.program at note
    obtain ⟨_,_,note⟩ := bind_read note
    dsimp only at note
    split at note
    · rename_i empty
      obtain ⟨_,absent,_⟩ := bind_read note
      have none := checked absent
      simp only [Bool.and_eq_true] at none
      exact ⟨List.isEmpty_iff.mp empty,List.isEmpty_iff.mp none.1⟩
    split at note
    · obtain ⟨_,_,note⟩ := bind_read note
      obtain ⟨_,_,note⟩ := bind_read note
      obtain ⟨_,_,note⟩ := bind_read note
      cases note
    · cases note

/-- A feature reaches the note only if every selected input declares it. -/
theorem feature_declared (ok : Arch.audit p b stripped = .ok (j,l)) {k bits bit : Nat}
    (kind : k ∈ LinkProperty.featureKinds) (row : (k,bits) ∈ p.job.propertyRows)
    (set : bits.testBit bit = true) :
    (∃ h ∈ loads b, h.segment.kind = 0x6474e553) ∧
    ∀ o ∈ LinkProperty.files p.job.source.input, (LinkProperty.word k o).testBit bit = true := by
  obtain ⟨_,same,_⟩ := (LinkProperty.listed _ _ _).mp row
  subst same
  refine ⟨?_,((LinkProperty.feature _ _ kind).mp set).2⟩
  rcases properties ok with ⟨empty,_⟩ | ⟨h,only,_,_⟩
  · rw [empty] at row
    cases row
  have mem : h ∈ (loads b).filter PropertyAudit.property := by rw [only]; simp
  obtain ⟨load,isProperty⟩ := List.mem_filter.mp mem
  exact ⟨h,load,beq_iff_eq.mp isProperty⟩

end LinkReference.Arch.Audit
