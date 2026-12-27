import ArrangeInputs

/-! An array has one GNU class. Its section can be found from any surviving
member, including a legacy constructor or a zero-sized input. -/
open LinkObjects LinkReference BaldStage RowFollows
namespace ArrangeClaims

private theorem family_of_output {a : List Nat} {f : LinkArrays.Family} (numbered : Order.numbered a = true)
    (called : Named.outputName a = f.name) : (LinkArrays.family a).isSome = true := by
  have same := (array_name numbered f).mpr called
  unfold LinkArrays.canonical LinkArrays.rename at same
  cases h : LinkArrays.family a with
  | some _ => rfl
  | none =>
    rw [h] at same
    change a = f.name at same
    subst a
    cases f <;> contradiction

/-- **All the requested array inputs, once each.** The ordinary array needs neither
a first-input lookup nor a claim about which parts were copied or appended later. -/
theorem Ran.array_inputs {σ : Type} [bald_output_apply_types.Foreign σ]
    {d : Demand} {raw : List ByteArray} {sizes : List Nat} {s : Sections} {m : BaldStage.Match}
    {b : BaldStage.Binding σ} {t : Target} (R : Ran d raw sizes s m b t)
    (scanned : Scanned t)
    (delivered : BinDelivers.Delivered d sizes s m b t R.out R.last R.all R.meant R.mine R.tail)
    {j : Job} (ordinary : t.job = Named.unframed j)
    {r : Request} {c : Named.Choice} (resolved : Named.Resolves r c j) (script : r.options.script = none)
    {x : SectionBounds.Binding} (bound : x ∈ c.bounds)
    {f : LinkArrays.Family} (array : x.edge.secName = f.name)
    (numbers : ∀ q ∈ t.job.parts, Order.numbered q.name = true)
    {p : Part} (mp : p ∈ t.job.parts) (family : LinkArrays.family p.name = some f) :
    (R.counted (R.out p.block.id)).Perm (j.parts.filter fun q => x.edge.ids.contains q.block.id) := by
  have small : x.edge.secName ≠ LinkReserved.ascii "LARGE_COMMON" := by
    rw [array]
    cases f <;> decide +kernel
  obtain ⟨called,same⟩ := bound_ids resolved script bound small (ordinary ▸ numbers)
  rw [← ordinary] at called same
  rw [← same]
  have title := DeliverSteps.family_output family
  have mixed : Named.mixed p.name = true := by
    unfold Named.mixed
    rw [title]
    cases f <;> decide +kernel
  have home (q : Part) (mq : q ∈ t.job.parts) :
      R.out q.block.id = R.out p.block.id ↔ Named.outputName q.name = f.name := by
    rw [delivered.meets p mp q mq]
    simp [Named.together,mixed,title]
  have unique := unique_parts scanned
  rw [List.map_append] at unique
  have distinct : t.job.parts.Nodup := (List.nodup_append.mp unique).1.of_map _
  refine (List.perm_ext_iff_of_nodup (R.counted_once _) (distinct.filter _)).mpr fun q => ?_
  rw [List.mem_filter]
  constructor
  · intro h
    have mq := (R.counted_iff.mp h).1
    exact ⟨mq,(called q mq).mpr (((home q mq).mp (R.home h)).trans array.symm)⟩
  · rintro ⟨mq,id⟩
    have eq := ((called q mq).mp id).trans array
    apply R.counted_iff.mpr
    rw [← (home q mq).mpr eq]
    exact ⟨mq,R.held q mq (.inl (family_of_output (numbers q mq) eq))⟩

#print axioms Ran.array_inputs
end ArrangeClaims
