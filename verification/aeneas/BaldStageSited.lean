import BaldStageEntries
import LinkReferencePartSites

/-! The reference guarantees what stage 84 asks about the parts of a target. -/
namespace BaldStage
open LinkObjects LinkPlan LinkReference LinkResolve

private theorem owns {p : Part} (shaped : Shaped p) (plain : Sharing.eligible p = true) :
    p.block.sites.map Site.offset = List.range p.size := by
  unfold Sharing.eligible at plain
  simp only [Bool.and_eq_true] at plain
  have full : p.zeroFill = false := by simpa using plain.1.1.1.1.1.1.1.2
  refine shaped.bytes full fun a ma => ?_
  have := List.all_eq_true.mp plain.1.1.2 a ma
  simp only [Bool.and_eq_true,beq_iff_eq] at this
  exact this.1

theorem sited {d : Demand} {t : Target} (h : Selects d t) : Sited t := by
  cases h with
  | ordinary mode resolved =>
    rename_i c j
    obtain ⟨_,_,_,_,_,_,_,_,_,decoded,_⟩ := resolved
    obtain ⟨_,_,rest⟩ := bind_read decoded
    obtain ⟨ms,_,rest⟩ := bind_read rest
    obtain ⟨_,_,rest⟩ := bind_read rest
    obtain ⟨j',parsed,rest⟩ := bind_read rest
    obtain ⟨_,_,rest⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq] at rest
    subst rest
    have all := parse_shape (.inl rfl) parsed
    have kept (p : Part) (mp : p ∈ (Named.unframed j').parts) : p ∈ j'.parts := (List.mem_filter.mp mp).1
    refine ⟨fun x no => (by cases no),rfl,rfl,fun p mp => ?_,fun p mp => ?_,fun p mp => ?_,fun p mp => owns (all p (kept p mp)).2⟩
    · simp only [Target.tls,Option.map_none,Option.getD_none,List.append_nil] at mp
      exact (all p (kept p mp)).1
    · simp only [Target.tls,Option.map_none,Option.getD_none,List.append_nil] at mp
      exact (all p (kept p mp)).2.owners
    · simp only [Target.tls,Option.map_none,Option.getD_none,List.append_nil] at mp
      exact (all p (kept p mp)).2.weakly
  | runtime mode prepared =>
    rename_i x
    obtain ⟨⟨j,files⟩,read,rest⟩ := bind_read prepared
    have all : ∀ p ∈ j.parts, belongs j.source p.block = true ∧ Shaped p := by
      obtain ⟨_,_,read⟩ := bind_read read
      obtain ⟨ms,_,read⟩ := bind_read read
      obtain ⟨_,_,read⟩ := bind_read read
      obtain ⟨j',parsed,read⟩ := bind_read read
      obtain ⟨_,_,read⟩ := bind_read read
      obtain ⟨_,_,read⟩ := bind_read read
      obtain ⟨_,_,read⟩ := bind_read read
      simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at read
      obtain ⟨rfl,_⟩ := read
      exact parse_shape (.inr rfl) parsed
    have made : ∃ reserved records, x = ⟨{j with
        source := {j.source with blocks := (((j.parts.filter (!·.block.unwind)).filter (!isTls ·.flags)).map Part.block), gc := false}
        parts := (j.parts.filter (!·.block.unwind)).filter (!isTls ·.flags)
        options := {j.options with script := none}},reserved,(j.parts.filter (!·.block.unwind)).filter (isTls ·.flags),records⟩ := by
      dsimp only at rest
      simp only [List.partition_eq_filter_filter] at rest
      split at rest <;>
      · obtain ⟨reserved,_,rest⟩ := bind_read rest
        obtain ⟨records,_,rest⟩ := bind_read rest
        simp only [pure,Except.pure,Except.ok.injEq] at rest
        exact ⟨reserved,_,rest.symm⟩
    obtain ⟨reserved,records,rfl⟩ := made
    have kept (p : Part) (mp : p ∈ (j.parts.filter (!·.block.unwind)).filter (!isTls ·.flags) ++
        (j.parts.filter (!·.block.unwind)).filter (isTls ·.flags)) : p ∈ j.parts := by
      rcases List.mem_append.mp mp with mp | mp <;> exact (List.mem_filter.mp (List.mem_filter.mp mp).1).1
    refine ⟨fun x eq => (by cases eq; rfl),rfl,rfl,fun p mp => (all p (kept p mp)).1,fun p mp => (all p (kept p mp)).2.owners,
      fun p mp => (all p (kept p mp)).2.weakly,
      fun p mp => owns (all p (kept p (List.mem_append_left _ mp))).2⟩

theorem reading_static (d : Demand) : Targets.Static d.reading := by
  unfold Equivalence.Demand.reading
  cases d.mode <;> simp [Targets.Static]

/-- The program comes from the objects of the command. -/
theorem of_command {d : Demand} {t : Target} (h : Selects d t) : ∃ arc gc opt j,
    archiveGroup d.request.regular.length d.request.archives d.reading = .ok arc ∧
    parseWith d.request.regular arc gc opt d.reading = .ok j ∧ (∀ p ∈ t.job.parts ++ t.tls, p ∈ j.parts) ∧
      t.job.absolute = j.absolute ∧ t.job.source.input = j.source.input := by
  cases h with
  | ordinary mode resolved =>
    obtain ⟨_,_,_,_,_,_,_,_,_,decoded,_⟩ := resolved
    obtain ⟨_,_,rest⟩ := bind_read decoded
    obtain ⟨ms,members,rest⟩ := bind_read rest
    obtain ⟨_,_,rest⟩ := bind_read rest
    obtain ⟨j',parsed,rest⟩ := bind_read rest
    obtain ⟨_,_,rest⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq] at rest
    subst rest
    simp only [Equivalence.Demand.reading,mode]
    refine ⟨ms,_,_,j',members,parsed,fun p mp => ?_,rfl,rfl⟩
    simp only [Target.tls,Option.map_none,Option.getD_none,List.append_nil] at mp
    exact (List.mem_filter.mp mp).1
  | runtime mode prepared =>
    obtain ⟨⟨j,files⟩,read,rest⟩ := bind_read prepared
    obtain ⟨_,_,read⟩ := bind_read read
    obtain ⟨ms,members,read⟩ := bind_read read
    obtain ⟨_,_,read⟩ := bind_read read
    obtain ⟨j',parsed,read⟩ := bind_read read
    obtain ⟨_,_,read⟩ := bind_read read
    obtain ⟨_,_,read⟩ := bind_read read
    obtain ⟨_,_,read⟩ := bind_read read
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at read
    obtain ⟨rfl,_⟩ := read
    simp only [Equivalence.Demand.reading,mode]
    refine ⟨ms,_,_,j',members,parsed,?_⟩
    dsimp only at rest
    simp only [List.partition_eq_filter_filter] at rest
    split at rest <;>
    · obtain ⟨reserved,_,rest⟩ := bind_read rest
      obtain ⟨records,_,rest⟩ := bind_read rest
      simp only [pure,Except.pure,Except.ok.injEq] at rest
      subst rest
      exact ⟨fun p mp => (List.mem_append.mp mp).elim (fun mp => (List.mem_filter.mp (List.mem_filter.mp mp).1).1)
          fun mp => (List.mem_filter.mp (List.mem_filter.mp mp).1).1,rfl,rfl⟩
/-- A part that Bald can merge is a section of a file that the reference read, with its bytes. -/
theorem sourced {d : Demand} {t : Target} (h : Selects d t) : ∀ p ∈ t.job.parts, Sharing.eligible p = true →
    ∃ idx b, Sourced idx b p := by
  obtain ⟨arc,gc,opt,j,_,parsed,kept,_⟩ := of_command h
  intro p mp plain
  rcases (parse_source (reading_static d) parsed p (kept p (List.mem_append_left _ mp))).2.2 with zero | ⟨idx,b,_,here⟩
  · unfold Sharing.eligible at plain
    simp only [Bool.and_eq_true] at plain
    have := plain.1.1.1.1.1.1.1.2
    simp [zero] at this
  · exact ⟨idx,b,here⟩

/-- Constants of the program have the numbers of absolute symbols. -/
theorem constant_ids {d : Demand} {t : Target} (h : Selects d t) :
    ∀ id ∈ t.job.absoluteIds, id = 0 ∨ id % LinkIndex.stride = LinkIndex.inputAbs := by
  obtain ⟨arc,gc,opt,j,_,ok,_,same,_⟩ := of_command h
  obtain ⟨⟨i,ps,xs⟩,decoded,pick⟩ := bind_read ok
  intro id mem
  rcases List.mem_append.mp (List.mem_eraseDups.mp mem) with h | h
  · unfold Job.assignmentIds at h
    split at h
    · exact .inl (List.mem_singleton.mp h)
    · cases h
  · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp h
    rw [same,(Targets.chosen pick).absolute] at mx
    exact .inr ((Targets.read (reading_static d) decoded).absolute x mx)

#print axioms sited
#print axioms sourced
#print axioms constant_ids
end BaldStage
