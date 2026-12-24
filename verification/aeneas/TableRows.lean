import PlacedRows

/-! The table of an input holds its slot. This is the field `tables` of `Kept`, from one row for each input. -/
open LinkReference
namespace TableRows
open StoreInput BinDelivers
open BaldStage (Cargo slotted cargo Copied Sections Match Binding Target Spot)
open LinkResolve hiding Demand
variable {σ : Type} [bald_output_apply_types.Foreign σ] {s : Sections} {m : Match} {b : Binding σ} {t : Target}
  {all mine : List Place} {meant : Place → Part} {tail : List Tail}

/-- Bald's row of the input `p` has the output section `k` and the offset `n`. -/
def Row (s : Sections) (m : Match) (p : Part) (k n : Nat) : Prop := ∃ file sec row, file < m.slots.length ∧
  p.block.id = m.section file sec ∧ s.placements file sec = some row ∧ row.out_sec.val + k = 2^32 - 1 ∧ row.offset.val = n

/-- Where packing puts the inputs of one output section, without what follows them. -/
def slots (meant : Place → Part) (mine : List Place) : List Nat := (RunPacking.pack 0 (mine.map fun a => (cargo (meant a)).2)).1

/-- Without a sort, the offsets of the binners are these slots. -/
theorem slots_binned {kind : Item → Aeneas.Std.U32} {o : bald_layout_bin_serial.bald_layout_merge_types.OutputSection} (h : Holds kind o mine)
    (means : ∀ a ∈ mine, BinRows.Means a.1 (meant a)) : slots meant mine = mine.map (·.2.2) := by
  have same : mine.map (fun a => (cargo (meant a)).2) = mine.map (·.1.item) := List.map_congr_left fun a ma => by
    have w := means a ma
    show (⟨_,_⟩ : RunPacking.Item) = ⟨_,_⟩
    rw [← w.align,← w.room]
  unfold slots
  rw [same,← h.packed]

/-- **The rows are the slots.** `first` is about the inputs of the binners, `rest` about what later steps add. -/
theorem spots {k : Nat} (small : k < 2^32 - 3) (first : ∀ e ∈ mine.zip (slots meant mine), Row s m (meant e.1) k e.2) {es : List Entities.Entry}
    (rest : ∀ p n, .part p ∈ tail → (cargo p,n) ∈ slotted (pieces meant mine tail) → Spot s m b t.job.source.input es p.block.id (k,n)) :
    ∀ p n, (cargo p,n) ∈ slotted (pieces meant mine tail) → Spot s m b t.job.source.input es p.block.id (k,n) := by
  intro p n me
  have whole := me
  unfold slotted pieces at me
  rw [List.map_append,RunPacking.pack_append,List.zip_append (by simp [RunPacking.pack_length])] at me
  rcases List.mem_append.mp me with h | h
  · rw [List.zip_map_left,List.map_map] at h
    obtain ⟨⟨a,x⟩,ma,eq⟩ := List.mem_map.mp h
    obtain ⟨same,rfl⟩ := Prod.mk.injEq .. ▸ eq
    have id : (meant a).block.id = p.block.id := by
      have := congrArg (fun c : Cargo => c.1) same
      simpa [cargo] using this
    obtain ⟨file,sec,row,lt,at_,here,target,rfl⟩ := first (a,x) ma
    rw [← id,at_]
    exact PlacedRows.row_spot lt here small target
  · obtain ⟨x,mx,eq⟩ := List.mem_map.mp (List.of_mem_zip h).1
    cases x with
    | part q =>
      -- The two parts have one number, so the place is that of `q`.
      have id : q.block.id = p.block.id := by
        have := congrArg (fun c : Cargo => c.1) eq
        simpa [cargo,Tail.cargo] using this
      rw [← id]
      refine rest q n mx ?_
      rwa [show cargo q = cargo p from eq]
    | pool item => simp [cargo,Tail.cargo] at eq

/-- **The field `tables` of `Kept`.** -/
theorem tables {out : Nat → Nat} {mine : Nat → List Place} {tail : Nat → List Tail}
    (small : ∀ p, Copied s m t p → out p.block.id < 2^32 - 3)
    (rows : ∀ k, ∀ e ∈ (mine k).zip (slots meant (mine k)), Row s m (meant e.1) k e.2)
    (rest : ∀ p, Copied s m t p → ∀ q n, .part q ∈ tail (out p.block.id) → (cargo q,n) ∈ slotted (pieces meant (mine (out p.block.id)) (tail (out p.block.id))) →
      ∀ es, Spot s m b t.job.source.input es q.block.id (out p.block.id,n)) :
    ∀ p, Copied s m t p → ∀ n, (cargo p,n) ∈ slotted (pieces meant (mine (out p.block.id)) (tail (out p.block.id))) → ∀ es,
      Spot s m b t.job.source.input es p.block.id (out p.block.id,n) :=
  fun p c n me es => spots (small p c) (rows _) (fun q n mq h => rest p c q n mq h es) p n me

/-- In a section that nothing sorted, the rows of the binners are the slots. -/
theorem rows_binned {d : BaldStage.Demand} {sizes : List Nat} {out : Nat → Nat} {last : bald_layout_bin_serial.bald_layout_script_types.OutSecs}
    {mine : Nat → List Place} {tail : Nat → List Tail} (K : Kept d sizes s m b t out last all meant mine tail) {k : Nat}
    (same : ∀ a ∈ mine k, mine k = all.filter (·.2.1 == a.2.1)) (rows : ∀ a ∈ mine k, Row s m (meant a) k a.2.2) :
    ∀ e ∈ (mine k).zip (slots meant (mine k)), Row s m (meant e.1) k e.2 := by
  intro e me
  have ma := (List.of_mem_zip me).1
  obtain ⟨there,loaded,_⟩ := K.members k _ ma
  obtain ⟨_,_,made⟩ := K.made _ there loaded
  obtain ⟨o,sec,_⟩ := made.kept
  rw [slots_binned (same _ ma ▸ K.laid.holds _ _ sec) fun c mc => K.means c (K.members k c mc).1 (K.members k c mc).2.1] at me
  obtain ⟨i,_,eq⟩ := List.mem_iff_getElem.mp me
  rw [List.getElem_zip,List.getElem_map] at eq
  rw [← eq]
  exact rows _ (List.getElem_mem _)

#print axioms slots_binned
#print axioms rows_binned
#print axioms spots
#print axioms tables
end TableRows
