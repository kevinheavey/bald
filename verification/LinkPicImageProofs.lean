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

private theorem pie_fields {j : Job} {relax pack : Bool} {plan : Plan} {fs : Manifest}
    (ok : piePlan j relax pack = .ok (plan,fs)) :
    ∃ l, fields j l (atId l (freshId j)) relax ⊆ plan.fields := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,last⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,_⟩ := last
  exact ⟨_,fun _ m => List.mem_append_left _ (List.mem_append_left _ m)⟩

private theorem produced {j : Job} {opts : Options} {x : Output}
    (ok : produce j opts = .ok x) :
    ∃ l, fields j l (atId l (freshId j)) opts.relax ⊆ x.plan.fields := by
  unfold produce at ok
  split at ok
  · obtain ⟨⟨plan,fs⟩,pie,endEq⟩ := bind_read ok
    simp only [pure,Except.pure,Except.ok.injEq] at endEq
    subst x
    exact pie_fields pie
  · obtain ⟨plan,static,endEq⟩ := bind_read ok
    simp only [pure,Except.pure,Except.ok.injEq] at endEq
    subst x
    exact static_fields static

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
  obtain ⟨_,_,more⟩ := bind_read ready
  obtain ⟨j,inputs,more⟩ := bind_read more
  obtain ⟨_,_,rest⟩ := bind_read inputs
  obtain ⟨ms,archive,rest⟩ := bind_read rest
  obtain ⟨_,_,parsed⟩ := bind_read rest
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨y,first,choice⟩ := bind_read more
  split at choice
  · obtain ⟨l,all⟩ := produced choice
    exact ⟨ms,j,l,false,x,archive,parsed,.inr rfl,ready,valid,all⟩
  · simp only [pure,Except.pure,Except.ok.injEq] at choice
    subst y
    obtain ⟨l,all⟩ := produced first
    exact ⟨ms,j,l,opts.relax,x,archive,parsed,.inl rfl,ready,valid,all⟩

end LinkReference.Pic
