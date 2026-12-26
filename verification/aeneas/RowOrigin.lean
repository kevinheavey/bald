import RowNames
import LiveGraph

/-! Requests come from the first decode. The final job has been decoded again with
linker definitions, and has passed archive selection, COMDAT selection and GC. -/
open LinkObjects LinkPlan LinkResolve LinkReference
namespace RowFollows

variable {reg arc : List ByteArray} {opt opt' : LinkOptions} {i i' : Input}
  {ps ps' : List Part} {xs xs' : List Absolute} {e : SectionBounds.Edge} {j : Job}

private theorem not_requested (request : e ∈ SectionBounds.requests opt i ps) :
    e.secName ≠ LinkReserved.ascii ".bss" ∧ e.secName ≠ LinkReserved.ascii ".lbss" ∧
      e.secName ≠ LinkReserved.ascii ".eh_frame" := by
  rcases request_name request with h | ⟨f,h⟩
  · refine ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_⟩ <;> rw [eq] at h <;> cases h
  · rw [h]
    cases f <;> decide +kernel

private theorem common_ne (request : e ∈ SectionBounds.requests opt i ps) (c : Common) (o : LinkOptions) :
    LinkArrays.canonical (commonPart o c).name ≠ e.secName := by
  obtain ⟨small,large,_⟩ := not_requested request
  simp only [commonPart]
  cases c.large
  · exact Ne.symm small
  · exact Ne.symm large

/-- The section ID determines the name in both decodes. For a requested input it
also rules out a COMMON symbol and an unwind record. -/
theorem original_name (old : decodeWith reg arc opt .reference = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' .reference = .ok (i',ps',xs'))
    {o : LinkOptions} {input : Input} {parts : List Part} (request : e ∈ SectionBounds.requests o input parts)
    {q p : Part} (mq : q ∈ ps) (mp : p ∈ ps') (same : q.block.id = p.block.id)
    (called : LinkArrays.canonical q.name = e.secName) :
    q.name = p.name ∧ p.block.unwind = false := by
  rcases BaldStage.Sources.part_source (.inl rfl) old q mq with ⟨c,_,rfl⟩ | ⟨idx,b,f,s,member,from_⟩
  · exact absurd called (common_ne request c opt)
  have low := BaldStage.numbered from_.read from_.here
  rcases BaldStage.Sources.part_source (.inl rfl) new p mp with ⟨c,_,rfl⟩ | ⟨idx',b',f',s',member',from'⟩
  · rw [from_.id] at same
    simp only [commonPart,Common.defn] at same
    unfold LinkIndex.inputCommon LinkIndex.stride at same
    omega
  have low' := BaldStage.numbered from'.read from'.here
  rw [from_.id,from'.id] at same
  obtain ⟨rfl,eq⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride; omega)).mp same
  cases Option.some.inj ((List.mk_mem_indexed_iff_getElem?.mp member).symm.trans (List.mk_mem_indexed_iff_getElem?.mp member'))
  cases Except.ok.inj (from_.read.symm.trans from'.read)
  obtain ⟨md,made,_,spelt⟩ := from_.named
  obtain ⟨md',made',_,spelt'⟩ := from'.named
  cases made.symm.trans made'
  rw [eq] at spelt
  have title := Except.ok.inj (spelt.symm.trans spelt')
  refine ⟨title,?_⟩
  rw [from'.unwind,← title]
  unfold isUnwind
  apply beq_eq_false_iff_ne.mpr
  intro frame
  rw [frame] at called
  exact (not_requested request).2.2 called.symm

/-- No script can discard sections between the two reads. Only live parts of the
final job are tested, so dead IDs on the original request require no witnesses. -/
theorem selected_ids (old : decodeWith reg arc opt .reference = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' .reference = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot)
    (chosen : Targets.Chosen opt' i' ps' xs' j) (script : opt.script = none)
    (request : e ∈ SectionBounds.requests opt i ps) :
    ∀ p ∈ j.parts, p.block.id ∈ e.ids ↔ LinkArrays.canonical p.name = e.secName ∧ p.block.unwind = false := by
  intro p mp
  have mem := chosen.parts.subset mp
  have title {q : Part} (mq : q ∈ ps) (id : q.block.id = p.block.id) (spelt : LinkArrays.canonical q.name = e.secName) :=
    original_name old new request mq mem id spelt
  rw [requested request,List.mem_map]
  constructor
  · rintro ⟨q,hq,id⟩
    obtain ⟨mq,spelt⟩ := List.mem_filter.mp hq
    have called := beq_iff_eq.mp spelt
    obtain ⟨same,plain⟩ := title (List.mem_filter.mp mq).1 id called
    exact ⟨same ▸ called,plain⟩
  · rintro ⟨called,_⟩
    rcases Targets.same_part old new slots mem (chosen.objects p mp) with ⟨q,mq,block,live⟩ | ⟨c,block⟩
    · have survives : q ∈ SectionBounds.surviving i ps opt := by
        unfold SectionBounds.surviving
        dsimp only
        rw [selectBy_eq]
        have won := chosen.survives p mp
        rw [Targets.same_discarded old new slots] at won
        exact List.mem_filter.mpr ⟨mq,by simp [belongs,block,live,won,LinkOptions.excluded,script]⟩
      have same := (original_name new old request mem mq (congrArg Block.id block.symm) called).1
      exact ⟨q,List.mem_filter.mpr ⟨survives,beq_iff_eq.mpr (same ▸ called)⟩,congrArg Block.id block⟩
    · have id : p.block.id % LinkIndex.stride = LinkIndex.inputCommon := by
        rw [block]
        exact (LinkIndex.split (by decide)).2
      obtain ⟨c,_,eq⟩ := (Targets.common_part new (.inl rfl)).mp ⟨mem,id⟩
      rw [eq] at called
      exact absurd called (common_ne request c opt')

/-- **IDs of an ordinary bound.** Start with the binding chosen by the reference.
Only members of the first selected class that survive into the final job are counted. -/
theorem bound_ids {r : Request} {c : Named.Choice} (resolved : Named.Resolves r c j)
    (script : r.options.script = none) {x : SectionBounds.Binding} (bound : x ∈ c.bounds)
    (small : x.edge.secName ≠ LinkReserved.ascii "LARGE_COMMON")
    (numbers : ∀ p ∈ (Named.unframed j).parts, Order.numbered p.name = true) :
    (∀ p ∈ (Named.unframed j).parts, x.edge.ids.contains p.block.id = true ↔ Named.outputName p.name = x.edge.secName) ∧
    ((Named.unframed j).parts.filter fun p => x.edge.ids.contains p.block.id) =
      (j.parts.filter fun p => x.edge.ids.contains p.block.id) := by
  obtain @⟨ms,i₀,ps₀,a₀,_,_,_,_,_,members,old,_,names,_,_,_,_,_,done,slots⟩ := resolved
  have request : x.edge ∈ SectionBounds.requests r.options i₀ ps₀ := by
    have active := List.mem_map_of_mem (f := SectionBounds.Binding.edge) bound
    dsimp only at names
    rw [names.1] at active
    unfold SectionBounds.active at active
    split at active
    · exact active
    · exact (List.mem_filter.mp active).1
  unfold decodedJob at done
  obtain ⟨_,_,done⟩ := bind_read done
  obtain ⟨ms',members',done⟩ := bind_read done
  obtain ⟨_,_,done⟩ := bind_read done
  obtain ⟨_,parsed,done⟩ := bind_read done
  obtain ⟨_,_,done⟩ := bind_read done
  cases done
  cases members.symm.trans members'
  obtain ⟨⟨i',ps',xs'⟩,new,pick⟩ := bind_read parsed
  have chosen := Targets.chosen pick
  rw [chosen.input] at slots
  have ids := selected_ids old new slots chosen script request
  constructor
  · intro p mp
    obtain ⟨here,plain⟩ := List.mem_filter.mp mp
    simp only [Bool.not_eq_true'] at plain
    rw [List.contains_iff_mem,ids p here,and_iff_left plain]
    rcases request_name request with c | ⟨f,h⟩
    · exact c_name c small _
    · rw [h]
      exact array_name (numbers p mp) f
  · exact unframed_inputs fun p mp frame inside => Bool.false_ne_true (((ids p mp).mp inside).2.symm.trans frame)

#print axioms bound_ids
#print axioms original_name
#print axioms selected_ids
end RowFollows
