import LinkReferenceEntityProofs

/-! Relate successful construction and validation to the input job and
its checked entry subdivision, including at alternate load addresses. -/
namespace LinkReference.Entities
open LinkObjects LinkPlan LinkResolve Relr.Elf
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {r : Request} {j : Job} {b : ByteArray} {l : Layout}

theorem packed_cases (j : Job) :
    packed j = j ∨ (packed j = lower j (entries j) ∧ Safe j (entries j)) := by
  cases h : expand j with
  | none => exact .inl (by simp [packed,h])
  | some q => exact .inr (by simpa [packed,h] using expanded h)

theorem link_correct (ok : link r = .ok b) : check r b = true := by
  unfold link at ok
  split at ok
  · rename_i err failed
    simp only [check,failed,SectionBounds.link_correct ok]
  · rename_i p resolved
    simp only [check,resolved,Merge.write_correct ok]

theorem checked_image (ok : check r b = true) :
    SectionBounds.check r true b = true ∨
    ∃ p, Boundaries.resolveWith r loadMap = .ok p ∧
      let q := packed p.job
      let xs := Sharing.aliases q
      Supported q ∧ Merge.Ready q xs ∧ (Merge.image q xs).dir.Present b ∧
      loads b = loadMap p.job ∧ Sharing.Verified q xs (Merge.placement q xs) b := by
  unfold check at ok
  split at ok
  · exact .inl ok
  · rename_i p parsed
    simp only [Merge.validateJob,Runtime.Image.check,Bool.and_eq_true,decide_eq_true_eq,
      validateAt_iff] at ok
    refine .inr ⟨p,parsed,?_,ok.1,ok.2.1,Merge.programs_read ok.2.1,Merge.verified ok.1 ok.2.1 ok.2.2⟩
    rcases packed_cases p.job with same | ⟨eq,safe⟩
    · obtain ⟨_,prepared,_⟩ := Boundaries.resolvedWith parsed
      rw [same]
      exact supported prepared
    rw [eq]
    exact safe.1

theorem audited {stripped} (ok : audit r b stripped = .ok l) :
    SectionBounds.audit r b stripped = .ok l ∨
    ∃ p, Boundaries.resolve r (some (loads b)) = .ok p ∧
      Safe p.job (entries p.job) ∧ SectionBounds.Loaded (lower p.job (entries p.job)) l b := by
  unfold audit at ok
  split at ok
  · cases ok
    exact .inl (by assumption)
  obtain ⟨_,_,more⟩ := bind_read ok
  split at more <;> try contradiction
  rename_i p resolved
  split at more <;> try contradiction
  rename_i q expandedJob
  split at more <;> try contradiction
  obtain ⟨_,accepted,last⟩ := bind_read more
  cases last
  obtain ⟨rfl,safe⟩ := expanded expandedJob
  have valid := checked accepted
  refine .inr ⟨p,resolved,safe,?_⟩
  dsimp only [Sharing.accept] at valid
  split at valid
  · exact .inl ((verifyAt_iff ..).mp valid)
  · exact .inr ⟨_,Sharing.verify_iff.mp valid⟩

end LinkReference.Entities
