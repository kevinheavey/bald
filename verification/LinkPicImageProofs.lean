import LinkPicProofs
import LinkPicFixedProofs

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

theorem pie_details {j : Job} {relax pack : Bool} {plan : Plan} {fs : Manifest}
    (ok : piePlan j relax pack = .ok (plan,fs)) :
    ∃ l, fields j l (atId l (freshId j)) relax ⊆ plan.fields ∧
      manifest j l (atId l (freshId j)) relax pack = .ok fs ∧
      plan.userEntry = target l j.start := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,spec,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,last⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  exact ⟨_,fun _ m => List.mem_append_left _ (List.mem_append_left _ m),spec,rfl⟩

theorem pie_fields {j : Job} {relax pack : Bool} {plan : Plan} {fs : Manifest}
    (ok : piePlan j relax pack = .ok (plan,fs)) :
    ∃ l, fields j l (atId l (freshId j)) relax ⊆ plan.fields ∧
      manifest j l (atId l (freshId j)) relax pack = .ok fs := by
  obtain ⟨l,body,spec,_⟩ := pie_details ok
  exact ⟨l,body,spec⟩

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

/-- A retry derives its symbol values from the final slot allocation. -/
theorem prepared_source {opts : Options} {r : Request} {x : Output}
    (ready : prepare opts r = .ok x) :
    ∃ src relax, source {opts with relax} r = .ok src ∧
      (relax = opts.relax ∨ relax = false) ∧ produce src.job {opts with relax} = .ok x := by
  obtain ⟨s,inputs,more⟩ := bind_read ready
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨y,first,choice⟩ := bind_read more
  split at choice
  · obtain ⟨retry,again,made⟩ := bind_read choice
    exact ⟨retry,false,again,.inr rfl,made⟩
  · simp only [pure,Except.pure,Except.ok.injEq] at choice
    subst y
    exact ⟨s,opts.relax,inputs,.inl rfl,first⟩

/-- Static PIE always uses the original inputs, even if a weak
_DYNAMIC probe would have been eligible in a fixed executable. -/
theorem prepared_pie {opts : Options} {r : Request} {x : Output}
    (ready : prepare opts r = .ok x) (pie : opts.pie) :
    ∃ j relax, input r = .ok j ∧ (relax = opts.relax ∨ relax = false) ∧
      produce j {opts with relax} = .ok x := by
  obtain ⟨src,relax,read,chosen,made⟩ := prepared_source ready
  simp only [source,pie,ite_true] at read
  obtain ⟨parsed,no,_,_,omitted⟩ := Fixed.direct_input read
  exact ⟨src.raw,relax,parsed,chosen,by simpa [Fixed.Resolution.job,no,omitted] using made⟩

private theorem effective {opts : Options} {r : Request} {src : Fixed.Resolution}
    (ok : source opts r = .ok src) :
    ∃ opt, input {r with options := opt} = .ok src.raw ∧ Fixed.Derived r opts.relax .ordinary src opt := by
  unfold source at ok
  split at ok
  · have h := Fixed.direct_input ok
    exact ⟨r.options,h.1,.inl ⟨rfl,h.2⟩⟩
  exact Fixed.resolved ok

/-- Every required object and every chosen physical archive member passed
the ordinary input checks, even when several occurrences have equal bytes. -/
theorem inspected_inputs {r : Request} {j : Job} (ok : input r = .ok j) :
    ∃ ms, archiveGroup r.regular.length r.archives .pic = .ok ms ∧
      parseWith r.regular ms r.gc r.options .pic = .ok j ∧
      (∀ b ∈ r.regular, inspect b (Packing.ScriptLayout.rules r.options) = .ok ()) ∧
      ∀ n b, ms[n]? = some b →
        some (r.regular.length + n) ∈ (LinkResolve.select j.source.input).map LinkResolve.Object.fileSlot →
        inspect b (Packing.ScriptLayout.rules r.options) = .ok () := by
  obtain ⟨_,_,rest⟩ := bind_read ok
  obtain ⟨ms,archive,rest⟩ := bind_read rest
  obtain ⟨_,regular,rest⟩ := bind_read rest
  obtain ⟨job,parsed,rest⟩ := bind_read rest
  obtain ⟨_,members,last⟩ := bind_read rest
  cases last
  refine ⟨ms,archive,parsed,Sequence.inspectAll_exact.mp regular,?_⟩
  intro n b atSlot selected
  exact Sequence.inspectAll_exact.mp members b (selected_member_slot.mpr ⟨n,atSlot,selected⟩)

theorem link_fields {opts : Options} {r : Request} {b : ByteArray} (ok : link opts r = .ok b) :
    ∃ ms src opt l relax x,
      archiveGroup r.regular.length r.archives .pic = .ok ms ∧
      Fixed.Derived r relax .ordinary src opt ∧
      parseWith r.regular ms r.gc opt .pic = .ok src.raw ∧
      source {opts with relax} r = .ok src ∧
      (relax = opts.relax ∨ relax = false) ∧
      prepare opts r = .ok x ∧ x.plan.ValidFile b ∧
      fields src.job l (atId l (freshId src.job)) relax ⊆ (x.plan.image b).fields := by
  have verified := link_correct ok
  obtain ⟨x,ready,_⟩ := bind_read ok
  simp only [check,ready,Bool.and_eq_true] at verified
  have valid := (check_iff ..).mp verified.1
  obtain ⟨src,relax,read,mode,made⟩ := prepared_source ready
  obtain ⟨opt,inputs,derived⟩ := effective read
  obtain ⟨ms,archive,parsed,_⟩ := inspected_inputs inputs
  obtain ⟨l,all⟩ := produced made
  exact ⟨ms,src,opt,l,relax,x,archive,derived,parsed,read,mode,ready,valid,all⟩

end LinkReference.Pic
