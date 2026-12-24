import BaldStageUses

/-! The place that the tables give a part, read backwards: only one row of them can be about it. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
variable {σ : Type} [Foreign σ] {s : Sections} {m : Match} {b : Binding σ} {i : LinkResolve.Input} {es : List Entities.Entry}

/-- The numbers of real sections fit in 32 bits, and those of COMMON symbols do not. -/
structure Numbered (s : Sections) (b : Binding σ) (i : LinkResolve.Input) : Prop where
  few : ∀ file sec p, s.placements file sec = some p → sec < 2^32
  commons : ∀ n k off v spelt t, (n,k,off) ∈ s.commons → b.globals[n.val]? = some v →
    bald_resolve_types.Global.impl.name v = .ok spelt → oracle i (key (spelt.val.map (·.val))) = some t →
      2^32 ≤ t.sectionId % LinkIndex.stride

/-- Two sections of one number are the same. -/
theorem Match.same {m : Match} (distinct : m.slots.Nodup) {file sec file' sec' : Nat} (here : file < m.slots.length)
    (there : file' < m.slots.length) (small : sec < 2^32) (small' : sec' < 2^32) (eq : m.section file sec = m.section file' sec') :
    file = file' ∧ sec = sec' := by
  unfold Match.section at eq
  obtain ⟨slot,rfl⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride; omega)).mp eq
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem here,List.getElem?_eq_getElem there,Option.getD_some] at slot
  exact ⟨(List.Nodup.getElem_inj_iff distinct).mp slot,rfl⟩

/-- A section that is copied as a whole has the place in its row. -/
theorem Spot.of_section {x : Nat × Nat} {id file sec : Nat} (spot : Spot s m b i es id x) (numbered : Numbered s b i)
    (distinct : (m.slots ++ m.note.toList).Nodup) (undivided : ∀ e ∈ es, e.id ≠ id) (here : file < m.slots.length)
    (small : sec < 2^32) (is : id = m.section file sec) :
    ∃ p o, s.placements file sec = some p ∧ p.out_sec.output_section = .ok (some o) ∧ x = (o.val,p.offset.val) := by
  cases spot with
  | whole there row out =>
    obtain ⟨rfl,rfl⟩ := Match.same (List.nodup_append.mp distinct).1 there here (numbered.few _ _ _ row) small is
    exact ⟨_,_,row,out,rfl⟩
  | entry me => exact absurd rfl (undivided _ me)
  | common mem global spelt found =>
    have := numbered.commons _ _ _ _ _ _ mem global spelt found
    rw [is] at this
    unfold Match.section at this
    rw [(LinkIndex.split (by unfold LinkIndex.stride; omega)).2] at this
    omega
  | note some_ _ =>
    unfold Match.section at is
    obtain ⟨slot,-⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride; omega)).mp is
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem here,Option.getD_some] at slot
    exact absurd slot.symm ((List.nodup_append.mp distinct).2.2 _ (List.getElem_mem here) _ (by simp [some_]))

/-- A COMMON symbol has the place in its row. -/
theorem Spot.of_common {x : Nat × Nat} {id : Nat} (spot : Spot s m b i es id x) (numbered : Numbered s b i)
    (undivided : ∀ e ∈ es, e.id ≠ id) (big : 2^32 ≤ id % LinkIndex.stride) :
    ∃ n v spelt t, (n,x.1,x.2) ∈ s.commons ∧ b.globals[n.val]? = some v ∧ bald_resolve_types.Global.impl.name v = .ok spelt ∧
      oracle i (key (spelt.val.map (·.val))) = some t ∧ t.sectionId = id := by
  cases spot with
  | whole there row out =>
    have := numbered.few _ _ _ row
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

#print axioms Spot.of_section
#print axioms Spot.of_common
#print axioms Spot.of_entry
end BaldStage
