import LinkPicProofs

/-! Project the lowered fields back out of a successful link. This
establishes the field inclusion used by the readback theorems from
the actual input bytes, including the out-of-range retry. -/
namespace LinkReference.Pic
open LinkLayout LinkObjects LinkPlan Relr.Elf

private theorem static_fields {j : Job} {relax : Bool} {plan : Plan}
    (ok : staticPlan j relax = .ok plan) :
    ∃ l, fields j l (atId l (freshId j)) relax ⊆ plan.fields := by
  obtain ⟨_,_,last⟩ := bind_read ok
  simp only [pure,Except.pure,Except.ok.injEq] at last
  subst plan
  exact ⟨_,List.Subset.refl _⟩

theorem pie_fields {j : Job} {relax pack : Bool} {plan : Plan} {fs : Manifest}
    (ok : piePlan j relax pack = .ok (plan,fs)) :
    ∃ l, fields j l (atId l (freshId j)) relax ⊆ plan.fields ∧
      manifest j l (atId l (freshId j)) relax pack = .ok fs := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,spec,more⟩ := bind_read more
  obtain ⟨_,_,last⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  exact ⟨_,fun _ m => List.mem_append_left _ (List.mem_append_left _ m),spec⟩

private theorem produced {j : Job} {opts : Options} {x : Output}
    (ok : produce j opts = .ok x) :
    ∃ l, fields j l (atId l (freshId j)) opts.relax ⊆ x.plan.fields := by
  unfold produce at ok
  split at ok
  · obtain ⟨⟨plan,fs⟩,pie,endEq⟩ := bind_read ok
    simp only [pure,Except.pure,Except.ok.injEq] at endEq
    subst x
    obtain ⟨l,all,_⟩ := pie_fields pie
    exact ⟨l,all⟩
  · obtain ⟨plan,static,endEq⟩ := bind_read ok
    simp only [pure,Except.pure,Except.ok.injEq] at endEq
    subst x
    exact static_fields static

/-- Both attempts lower the same input. Only the relaxation policy can change. -/
theorem prepared {opts : Options} {r : Request} {x : Output}
    (ready : prepare opts r = .ok x) :
    ∃ j relax, input r = .ok j ∧ (relax = opts.relax ∨ relax = false) ∧
      produce j { opts with relax } = .ok x := by
  obtain ⟨_,_,more⟩ := bind_read ready
  obtain ⟨j,inputs,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨y,first,choice⟩ := bind_read more
  split at choice
  · exact ⟨j,false,inputs,.inr rfl,choice⟩
  · simp only [pure,Except.pure,Except.ok.injEq] at choice
    subst y
    exact ⟨j,opts.relax,inputs,.inl rfl,first⟩

theorem link_fields {opts : Options} {r : Request} {b : ByteArray} (ok : link opts r = .ok b) :
    ∃ ms j l relax x,
      archiveGroup r.regular.length r.archives .pic = .ok ms ∧
      parseWith r.regular ms r.gc r.options .pic = .ok j ∧
      (relax = opts.relax ∨ relax = false) ∧
      prepare opts r = .ok x ∧ x.plan.ValidFile b ∧
      fields j l (atId l (freshId j)) relax ⊆ (x.plan.image b).fields := by
  have verified := link_correct ok
  obtain ⟨x,ready,_⟩ := bind_read ok
  simp only [check,ready,Bool.and_eq_true] at verified
  have valid := (check_iff ..).mp verified.1
  obtain ⟨j,relax,inputs,mode,made⟩ := prepared ready
  obtain ⟨_,_,rest⟩ := bind_read inputs
  obtain ⟨ms,archive,rest⟩ := bind_read rest
  obtain ⟨_,_,parsed⟩ := bind_read rest
  obtain ⟨l,all⟩ := produced made
  exact ⟨ms,j,l,relax,x,archive,parsed,mode,ready,valid,all⟩

end LinkReference.Pic
