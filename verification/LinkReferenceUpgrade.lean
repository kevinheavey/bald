import LinkReferenceCommon

/-! Archive extraction with COMMON requests. The cause must be in a
file already live before the pull. No eligible upgrade can be missed
when extraction finishes. Group selection is a separate, later pass. -/
namespace LinkResolve
set_option maxRecDepth 4096

def Demand.Origin (mode : ArchiveMode) (live : List Object) (d : Demand) : Prop :=
  d.owner ∈ live ∧
  ((d.upgrade = false ∧ d.ref ∈ d.owner.refs) ∨
   (mode ≠ .lazy ∧ d.upgrade = true ∧ d.ref.weak = false ∧
    ∃ x ∈ d.owner.defs, x.key = d.ref.key ∧ x.common ≠ none))

theorem demand_iff {mode live d} :
    d ∈ demands mode live ↔ d.Origin mode live := by
  obtain ⟨owner,⟨k,weak⟩,upgrade⟩ := d
  simp only [demands,List.mem_flatMap,Demand.Origin]
  constructor
  · rintro ⟨o,m,h⟩
    split at h
    · obtain ⟨_,r,e⟩ := List.mem_map.mp h
      cases e
      exact ⟨m,.inl ⟨rfl,r⟩⟩
    rename_i enabled
    rcases List.mem_append.mp h with refs | common
    · obtain ⟨_,r,e⟩ := List.mem_map.mp refs
      cases e
      exact ⟨m,.inl ⟨rfl,r⟩⟩
    obtain ⟨x,mem,h⟩ := List.mem_filterMap.mp common
    split at h <;> try contradiction
    rename_i yes
    cases h
    exact ⟨m,.inr ⟨by simpa using enabled,rfl,rfl,x,mem,rfl,Option.isSome_iff_ne_none.mp yes⟩⟩
  · rintro ⟨m,⟨rfl,ref⟩ | ⟨enabled,rfl,rfl,x,mem,key,common⟩⟩
    · refine ⟨owner,m,?_⟩
      split
      · exact List.mem_map_of_mem ref
      exact List.mem_append_left _ (List.mem_map_of_mem ref)
    refine ⟨owner,m,?_⟩
    simp only [beq_eq_false_iff_ne.mpr enabled,Bool.false_eq_true,ite_false]
    exact List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨x,mem,by simp [Option.isSome_iff_ne_none.mpr common,key]⟩)

theorem Trace.reason {mode live pool os o} (trace : Trace mode live pool os)
    (seen : o ∈ os) (later : o ∉ live) :
    ∃ before after remaining d, os = before ++ o :: after ∧ o ∈ remaining ∧
      Demand.Origin mode before d ∧
      First (Eligible mode before) (probes mode before remaining) (d,o) := by
  induction trace with
  | stop => exact False.elim (later seen)
  | @step live pool x result pull rest ih =>
    by_cases eq : o = x
    · subst x
      obtain ⟨tail,eq⟩ := LinkReference.regular_prefix rest
      obtain ⟨d,first⟩ := pull
      have member : (d,o) ∈ probes mode live pool := by
        obtain ⟨_,_,_,parts,_⟩ := first
        simp [parts]
      have items := probes_iff.mp member
      exact ⟨live,tail,pool,d,by simpa using eq,items.2,demand_iff.mp items.1,first⟩
    exact ih seen (by simp [later,eq])

end LinkResolve

namespace LinkReference
open LinkResolve LinkObjects
set_option maxRecDepth 4096

variable {r : Request} {j : Job}

theorem extraction_mode (ok : prepare r = .ok j) : j.source.input.mode = r.options.archiveMode := by
  obtain ⟨_,_,parsed⟩ := prepared_inputs ok
  obtain ⟨parts,read⟩ := (parsed_plan parsed).inputs
  obtain ⟨_,_,more⟩ := bind_read read
  obtain ⟨_,_,result⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at result
  rw [← result.1,unitInput]

/-- A tentative declaration can be upgraded only by a real strong
definition. LLD requires a later input. GNU excludes function providers. -/
theorem upgrade_closed (ok : prepare r = .ok j) {owner member : Object} {d x : Defn}
    (selected : owner ∈ select j.source.input) (row : d ∈ owner.defs) (common : d.common ≠ none)
    (enabled : r.options.archiveMode ≠ .lazy)
    (provider : member ∈ j.source.input.archive) (real : x ∈ member.defs)
    (same : x.key = d.key) (strong : x.weak = false) (defined : x.common = none)
    (later : r.options.archiveMode = .fortran → owner.fileSlot.getD 0 < member.fileSlot.getD 0)
    (data : r.options.archiveMode = .gnu → x.kind ≠ 2) :
    ∃ o ∈ select j.source.input, ∃ w ∈ o.defs,
      w.key = d.key ∧ w.weak = false ∧ w.common = none ∧
        (w ∈ unmasked j.source.input ∨ w.sectionId ∈ discarded j.source.input) := by
  let q : Demand := ⟨owner,⟨d.key,false⟩,true⟩
  have trace := (select_exact j.source.input _).mp rfl
  have mode := extraction_mode ok
  have m : q ∈ demands j.source.input.mode (select j.source.input) :=
    demand_iff.mpr ⟨selected,.inr ⟨by rwa [mode],rfl,rfl,d,row,rfl,common⟩⟩
  have can : Offers j.source.input.mode q member := by
    rw [mode]
    refine ⟨?_,x,real,⟨same,.inr ⟨strong,defined⟩⟩,?_⟩
    · by_cases f : r.options.archiveMode = .fortran
      · exact .inr (.inr (later f))
      exact .inl f
    by_cases g : r.options.archiveMode = .gnu
    · exact .inr (.inr (data g))
    exact .inr (.inl g)
  obtain ⟨o,chosen,y,active,eq,hard⟩ :=
    trace.settled q m rfl member (List.mem_append_right _ provider) can
  obtain ⟨hard,regular⟩ := hard.resolve_left (by simp [q])
  refine ⟨o,chosen,y,active,eq,hard,regular,?_⟩
  by_cases gone : y.sectionId ∈ discarded j.source.input
  · exact .inr gone
  exact .inl (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨o,chosen,active⟩,by simp [gone]⟩)

end LinkReference
