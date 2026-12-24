import BaldStageUses

/-! The place that the tables give a part, read backwards: only one row of them can be about it. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
variable {σ : Type} [Foreign σ] {s : Sections} {m : Match} {b : Binding σ} {i : LinkResolve.Input} {es : List Entities.Entry}

/-- The numbers of real sections fit in 32 bits, and those of COMMON symbols do not. -/
structure Numbered (s : Sections) (m : Match) (b : Binding σ) (i : LinkResolve.Input) : Prop where
  few : ∀ file sec p, s.placements file sec = some p → sec < 2^32
  /-- `SameFiles.small` says this. -/
  small : ∀ file sec, sec < 2^32 → m.place file sec < 2^32
  /-- Only sections with contents have a place, and `Moved.own` says this for them. -/
  own : ∀ file sec p o, s.placements file sec = some p → p.out_sec.output_section = .ok (some o) →
    ∀ n, m.place file n = m.place file sec → n = sec
  /-- The same for merged sections, which have a table instead. -/
  merged : ∀ file sec p n, s.placements file sec = some p → p.checked_merge_map = .ok (some n) →
    ∀ k, m.place file k = m.place file sec → k = sec
  commons : ∀ n k off v spelt t, (n,k,off) ∈ s.commons → b.globals[n.val]? = some v →
    bald_resolve_types.Global.impl.name v = .ok spelt → oracle i (key (spelt.val.map (·.val))) = some t →
      2^32 ≤ t.sectionId % LinkIndex.stride

/-- Two sections of one number are in the same file and have the same number there. -/
theorem Match.same {m : Match} (distinct : m.slots.Nodup) {file sec file' sec' : Nat} (here : file < m.slots.length)
    (there : file' < m.slots.length) (small : m.place file sec < 2^32) (small' : m.place file' sec' < 2^32)
    (eq : m.section file sec = m.section file' sec') : file = file' ∧ m.place file sec = m.place file' sec' := by
  unfold Match.section at eq
  obtain ⟨slot,same⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride; omega)).mp eq
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem here,List.getElem?_eq_getElem there,Option.getD_some] at slot
  exact ⟨(List.Nodup.getElem_inj_iff distinct).mp slot,same⟩

/-- A section that is copied as a whole has the place in its row. -/
theorem Spot.of_section {x : Nat × Nat} {id file sec : Nat} (spot : Spot s m b i es id x) (numbered : Numbered s m b i)
    (distinct : (m.slots ++ m.note.toList).Nodup) (undivided : ∀ e ∈ es, e.id ≠ id) (here : file < m.slots.length)
    (small : sec < 2^32) (is : id = m.section file sec) :
    ∃ p o, s.placements file sec = some p ∧ p.out_sec.output_section = .ok (some o) ∧ x = (o.val,p.offset.val) := by
  cases spot with
  | whole there row out =>
    obtain ⟨rfl,same⟩ := Match.same (List.nodup_append.mp distinct).1 there here
      (numbered.small _ _ (numbered.few _ _ _ row)) (numbered.small _ _ small) is
    obtain rfl := numbered.own _ _ _ _ row out _ same.symm
    exact ⟨_,_,row,out,rfl⟩
  | entry me => exact absurd rfl (undivided _ me)
  | common mem global spelt found =>
    have big := numbered.commons _ _ _ _ _ _ mem global spelt found
    have few := numbered.small file sec small
    rw [is] at big
    unfold Match.section at big
    rw [(LinkIndex.split (by unfold LinkIndex.stride; omega)).2] at big
    omega
  | note some_ _ =>
    unfold Match.section at is
    have := numbered.small file sec small
    obtain ⟨slot,-⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride; omega)).mp is
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem here,Option.getD_some] at slot
    exact absurd slot.symm ((List.nodup_append.mp distinct).2.2 _ (List.getElem_mem here) _ (by simp [some_]))

/-- A COMMON symbol has the place in its row. -/
theorem Spot.of_common {x : Nat × Nat} {id : Nat} (spot : Spot s m b i es id x) (numbered : Numbered s m b i)
    (undivided : ∀ e ∈ es, e.id ≠ id) (big : 2^32 ≤ id % LinkIndex.stride) :
    ∃ n v spelt t, (n,x.1,x.2) ∈ s.commons ∧ b.globals[n.val]? = some v ∧ bald_resolve_types.Global.impl.name v = .ok spelt ∧
      oracle i (key (spelt.val.map (·.val))) = some t ∧ t.sectionId = id := by
  cases spot with
  | @whole file _ _ _ there row out =>
    have := numbered.small file _ (numbered.few _ _ _ row)
    unfold Match.section at big
    rw [(LinkIndex.split (by unfold LinkIndex.stride; omega)).2] at big
    omega
  | entry me => exact absurd rfl (undivided _ me)
  | common mem global spelt found => exact ⟨_,_,_,_,mem,global,spelt,found,rfl⟩
  | note some_ _ =>
    rw [(LinkIndex.split (by unfold LinkIndex.stride; omega)).2] at big
    omega

/-- An entry has the place that the table of its section gives it. -/
theorem Spot.of_entry {x : Nat × Nat} {e : Entities.Entry} (spot : Spot s m b i es e.id x) (me : e ∈ es)
    (once : ∀ y ∈ es, y.id = e.id → y = e)
    (away : (∀ file sec p o, s.placements file sec = some p → p.out_sec.output_section = .ok (some o) →
        e.id ≠ m.section file sec) ∧ (∀ n, m.note = some n → e.id ≠ 1 + LinkIndex.stride * n) ∧
      ∀ n k off v spelt t, (n,k,off) ∈ s.commons → b.globals[n.val]? = some v → bald_resolve_types.Global.impl.name v = .ok spelt →
        oracle i (key (spelt.val.map (·.val))) = some t → e.id ≠ t.sectionId) :
    ∃ file sec p n fr f, file < m.slots.length ∧ e.owner = m.section file sec ∧ s.placements file sec = some p ∧
      p.checked_merge_map = .ok (some n) ∧ s.merges[n.val]? = some fr ∧ f ∈ fr.entries ∧ f.in_off.val ≤ e.span.start ∧
        e.span.stop ≤ f.in_off.val + f.len.val ∧ x = (fr.output.val,f.out_off.val + (e.span.start - f.in_off.val)) := by
  generalize hid : e.id = id at spot
  cases spot with
  | whole there row out => exact absurd hid (away.1 _ _ _ _ row out)
  | entry my there own row map table mf low high =>
    obtain rfl := once _ my hid.symm
    exact ⟨_,_,_,_,_,_,there,own,row,map,table,mf,low,high,rfl⟩
  | common mem global spelt found => exact absurd hid (away.2.2 _ _ _ _ _ _ mem global spelt found)
  | note some_ _ => exact absurd hid (away.2.1 _ some_)

/-! ## Parts that stay whole -/

variable {t : Target} {g : Plan}

private theorem pieces_apart {xs : List Part} {f : Part → List Part} (nodup : ((xs.flatMap f).map (·.block.id)).Nodup) {p q : Part}
    (mp : p ∈ xs) (mq : q ∈ xs) (ne : p ≠ q) {x y : Part} (mx : x ∈ f p) (my : y ∈ f q) : x.block.id ≠ y.block.id := by
  rw [List.map_flatMap] at nodup
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp mp
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mq
  have two := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp nodup).2
  intro eq
  have left := List.mem_map_of_mem (f := (·.block.id)) mx
  have right := List.mem_map_of_mem (f := (·.block.id)) my
  rw [← eq] at right
  rcases Nat.lt_trichotomy n k with lt | rfl | lt
  · exact two n k hn hk lt left right
  · exact ne rfl
  · exact two k n hk hn lt right left

private theorem piece {r : Resolve} {p : Part} (whole : ∀ e ∈ es, e.owner ≠ p.block.id) :
    ∃ q ∈ Entities.parts r es p, q.block.id = p.block.id := by
  have none_ : es.filter (fun e => e.owner == p.block.id) = [] :=
    List.filter_eq_nil_iff.mpr fun e me => by simpa using whole e me
  unfold Entities.parts
  simp only [none_,List.isEmpty_nil,ite_true]
  exact ⟨_,List.mem_singleton_self _,rfl⟩

private theorem whole_job {p : Part} (mem : p ∈ t.job.parts) (whole : ∀ e ∈ g.entries, e.owner ≠ p.block.id) :
    ∃ q ∈ (g.cut t).parts, q.block.id = p.block.id := by
  unfold Plan.cut Frames.Audit.cut
  split
  · exact ⟨_,store_parts .. ▸ List.mem_map_of_mem mem,stored_id ..⟩
  · obtain ⟨q,mq,id⟩ := piece (r := oracle (Named.store t.job g.stored).source.input) (p := Named.stored g.stored p)
      (fun e me => by rw [stored_id]; exact whole e me)
    exact ⟨q,List.mem_flatMap.mpr ⟨_,store_parts .. ▸ List.mem_map_of_mem mem,mq⟩,id.trans (stored_id ..)⟩

private theorem whole_tls {p : Part} (mem : p ∈ t.tls) (whole : ∀ e ∈ g.entries, e.owner ≠ p.block.id) :
    ∃ q ∈ g.tls t, q.block.id = p.block.id := by
  unfold Target.tls at mem
  unfold Plan.tls
  cases some_ : t.runtime with
  | none => rw [some_] at mem; cases mem
  | some x =>
    rw [some_] at mem
    obtain ⟨q,mq,id⟩ : ∃ q ∈ Frames.Audit.initial x g.stored, q.block.id = p.block.id := by
      unfold Frames.Audit.initial
      split
      · exact ⟨p,mem,rfl⟩
      · exact ⟨_,List.mem_map_of_mem mem,stored_id ..⟩
    simp only [Frames.Audit.moved]
    split
    · exact ⟨q,mq,id⟩
    · obtain ⟨y,my,same⟩ := piece (r := oracle x.job.source.input) (p := q) (fun e me => id ▸ whole e me)
      exact ⟨y,List.mem_flatMap.mpr ⟨q,mq,my⟩,same.trans id⟩

/-- A part that is not divided is also a part of the plan. -/
theorem whole_part {p : Part} (mem : p ∈ t.job.parts ++ t.tls) (whole : ∀ e ∈ g.entries, e.owner ≠ p.block.id) :
    ∃ q ∈ g.parts t, q.block.id = p.block.id := by
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨q,mq,id⟩ := whole_job mem whole
    exact ⟨q,List.mem_append_left _ mq,id⟩
  · obtain ⟨q,mq,id⟩ := whole_tls mem whole
    exact ⟨q,List.mem_append_right _ mq,id⟩

/-- No entry has the number of a part that is not divided. -/
theorem Merged.alone (merged : Merged s m b t g) {p : Part} (mem : p ∈ t.job.parts ++ t.tls)
    (whole : ∀ e ∈ g.entries, e.owner ≠ p.block.id) : ∀ e ∈ g.entries, e.id ≠ p.block.id := by
  intro e me eq
  obtain ⟨_,q,mq,own,_⟩ := (merged.divides.resolve_left (List.ne_nil_of_mem me)).2.1 e me
  have lower : (g.cut t).parts = (Named.store t.job g.stored).parts.flatMap
      (Entities.parts (oracle (Named.store t.job g.stored).source.input) g.entries) := by
    unfold Plan.cut Frames.Audit.cut
    rw [show g.entries.isEmpty = false by simpa using List.ne_nil_of_mem me]
    rfl
  -- The part of the entry.
  obtain ⟨x,mx,id⟩ : ∃ x ∈ Entities.parts (oracle (Named.store t.job g.stored).source.input) g.entries q, x.block.id = e.id := by
    have mf : e ∈ g.entries.filter (fun e => e.owner == q.block.id) := List.mem_filter.mpr ⟨me,beq_iff_eq.mpr own⟩
    unfold Entities.parts
    simp only [show (g.entries.filter (fun e => e.owner == q.block.id)).isEmpty = false by simpa using List.ne_nil_of_mem mf,
      Bool.false_eq_true,ite_false]
    exact ⟨_,List.mem_map_of_mem mf,rfl⟩
  have nodup := (List.nodup_append.mp merged.distinct).1
  unfold Plan.parts at nodup
  rw [List.map_append,lower] at nodup
  obtain ⟨one,_,two⟩ := List.nodup_append.mp nodup
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨y,my,same⟩ := piece (r := oracle (Named.store t.job g.stored).source.input) (p := Named.stored g.stored p)
      (fun e me => by rw [stored_id]; exact whole e me)
    refine pieces_apart one mq (store_parts .. ▸ List.mem_map_of_mem mem) (fun h => ?_) mx my (id.trans (eq.trans ?_))
    · exact whole e me (own.trans (h ▸ stored_id ..))
    · exact (same.trans (stored_id ..)).symm
  · obtain ⟨y,my,same⟩ := whole_tls mem whole
    exact two _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨q,mq,mx⟩)) _ (List.mem_map_of_mem my) (id.trans (eq.trans same.symm))

/-- Only sections that the reference would merge are divided. -/
theorem Merged.whole (merged : Merged s m b t g) {p : Part}
    (sorts : ∀ q ∈ t.job.parts, q.block.id = p.block.id → q.flags &&& 3 ≠ 2) : ∀ e ∈ g.entries, e.owner ≠ p.block.id := by
  intro e me eq
  obtain ⟨_,q,mq,own,able,_⟩ := (merged.divides.resolve_left (List.ne_nil_of_mem me)).2.1 e me
  rw [store_parts] at mq
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mq
  have flags : (Named.stored g.stored x).flags = x.flags := by unfold Named.stored; split <;> rfl
  simp only [Sharing.eligible,Bool.and_eq_true,beq_iff_eq,flags] at able
  exact sorts x mx ((stored_id ..).symm.trans (own.symm.trans eq)) (by simp_all)

#print axioms Spot.of_section
#print axioms Spot.of_common
#print axioms Spot.of_entry
#print axioms whole_part
#print axioms Merged.alone
#print axioms Merged.whole
end BaldStage
