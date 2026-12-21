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

/-- Without SHF_MERGE there are neither subdivisions nor aliases.
The original layout and directory survive the whole entry pass. -/
theorem unmarked_layout (j : Job) (plain : ∀ p ∈ j.parts, p.flags &&& 16 = 0) :
    let q := packed j
    let xs := Sharing.aliases q
    q = j ∧ xs = [] ∧ Merge.placement q xs = layout j ∧ (Merge.image q xs).dir = directory j := by
  have skip (p : Part) (m : p ∈ j.parts) : Sharing.eligible p = false := by
    simp [Sharing.eligible,plain p m]
  have noSplits (refs : List (Nat × Option Nat)) :
      j.parts.flatMap (fun p => (split refs p).map (p.block.id,·)) = [] := by
    simp only [List.flatMap_eq_nil_iff,List.map_eq_nil_iff]
    intro p m
    simp [split,skip p m]
  have noEntries : entries j = [] := by
    simp [entries,noSplits]
  have noCandidates : (j.parts.filter fun p => Sharing.eligible p &&
      !(j.options.hints.map Prod.fst).contains p.block.id) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p m
    simp [skip p m]
  have unchanged : packed j = j := by simp [packed,expand,noEntries]
  have separate : Sharing.aliases j = [] := by
    simp only [Sharing.aliases,noCandidates]
    simp [Sharing.collect]
  simp only [unchanged,separate,true_and]
  exact Merge.separate_layout j

theorem resolved (ok : resolve r = .ok j) :
    Supported j ∧
      ((∃ p, Boundaries.resolveWith r loadMap = .ok p ∧ j = packed p.job) ∨
       (∃ p, SectionBounds.provide r .ordinary = .ok (some p) ∧ j = p.job)) := by
  rcases SectionBounds.run_ok ok with plain | ⟨p,found,made⟩
  · obtain ⟨p,parsed,done⟩ := bind_read plain
    cases done
    refine ⟨?_,.inl ⟨p,parsed,rfl⟩⟩
    rcases packed_cases p.job with same | ⟨eq,safe⟩
    · obtain ⟨_,prepared,_⟩ := Boundaries.resolvedWith parsed
      rw [same]
      exact supported prepared
    rw [eq]
    exact safe.1
  cases made
  exact ⟨(SectionBounds.provided found).1.2.2.2,.inr ⟨p,found,rfl⟩⟩

theorem link_correct (ok : link r = .ok b) : check r b = true := by
  obtain ⟨j,found,built⟩ := bind_read ok
  simp only [check,found,Merge.write_correct built]

theorem check_iff : check r b = true ↔ ∃ j, resolve r = .ok j ∧ Merge.validateJob j b = true := by
  cases h : resolve r <;> simp [check,h]

theorem checked_image (ok : check r b = true) :
    ∃ j, resolve r = .ok j ∧
      let xs := Sharing.aliases j
      Supported j ∧ Merge.Ready j xs ∧ (Merge.image j xs).dir.Present b ∧
      loads b = Merge.loadMap j ∧ Sharing.Verified j xs (Merge.placement j xs) b := by
  obtain ⟨j,found,valid⟩ := check_iff.mp ok
  exact ⟨j,found,(resolved found).1,Merge.checked_image valid⟩

/-- Identical bytes alone never justify sharing. If either contribution
lacks SHF_MERGE, their address ranges in the checked layout are disjoint. -/
theorem unmarked_apart (ok : check r b = true) (found : resolve r = .ok j) :
    let l := Merge.placement j (Sharing.aliases j)
    j.parts.Pairwise fun p q => p.flags &&& 16 = 0 ∨ q.flags &&& 16 = 0 → Apart l p q := by
  obtain ⟨_,resolved,_,ready,_⟩ := checked_image ok
  rw [found] at resolved
  cases resolved
  apply List.Pairwise.imp _ (Sharing.overlap ready.1)
  intro p q overlap unmarked
  apply Decidable.byContradiction
  intro touches
  obtain ⟨left,right,_⟩ := overlap touches
  exact unmarked.elim left right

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
