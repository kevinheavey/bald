import TableRows

/-! COMMON symbols go behind the inputs of `.bss` in one block. Their rows are the slots of the block, which
`CommonPack.pack_exact` gives from the end of the section on. -/
open LinkReference LinkPlan
namespace CommonRows
open BinDelivers
open BaldStage (Cargo slotted cargo Sections Match Binding Target Spot)
open LinkResolve hiding Demand
variable {σ : Type} [bald_output_apply_types.Foreign σ] {s : Sections} {m : Match} {b : Binding σ} {t : Target}

/-- Bald's row of a COMMON symbol has the output section `k` and the offset `n`. -/
def Row (s : Sections) (b : Binding σ) (i : Input) (p : BinDelivers.Part) (k n : Nat) : Prop := ∃ g v spelt d, (g,k,n) ∈ s.commons ∧
  b.globals[g.val]? = some v ∧ bald_output_apply_types.bald_resolve_types.Global.impl.name v = .ok spelt ∧
    oracle i (LinkObjects.key (spelt.val.map (·.val))) = some d ∧ d.sectionId = p.block.id

theorem row_spot {i : Input} {es : List Entities.Entry} {p : Part} {k n : Nat} (r : Row s b i p k n) : Spot s m b i es p.block.id (k,n) := by
  obtain ⟨g,v,spelt,d,mem,known,spells,found,is⟩ := r
  rw [← is]
  exact .common mem known spells found

/-- A piece that is not a range for merged entries has one slot. -/
theorem one_slot {xs : List Cargo} (once : xs.Pairwise fun x y => x.1 = y.1 → x.1 = .pool) {x : Cargo} (plain : x.1 ≠ .pool) {n l : Nat}
    (one : (x,n) ∈ slotted xs) (two : (x,l) ∈ slotted xs) : n = l := by
  unfold slotted at one two
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp one
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp two
  rw [List.getElem_zip] at ei ej
  obtain ⟨xi,rfl⟩ := Prod.mk.inj ei
  obtain ⟨xj,rfl⟩ := Prod.mk.inj ej
  have li : i < xs.length := by simp at hi; omega
  have lj : j < xs.length := by simp at hj; omega
  have : i = j := by
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact absurd (List.pairwise_iff_getElem.mp once i j li lj lt (by rw [xi,xj])) (by rw [xi]; exact plain)
    · exact eq
    · exact absurd (List.pairwise_iff_getElem.mp once j i lj li gt (by rw [xi,xj])) (by rw [xj]; exact plain)
  subst this; rfl

/-- **A block of COMMON symbols has the slots that packing gives it**, if it starts at the end of the pieces before it. -/
theorem block_spots {k start : Nat} {front back : List Cargo} {cs : List BinDelivers.Part}
    (once : (front ++ (cs.map cargo ++ back)).Pairwise fun x y => x.1 = y.1 → x.1 = .pool)
    (begins : start = (RunPacking.pack 0 (front.map Prod.snd)).2)
    (rows : ∀ e ∈ cs.zip (RunPacking.pack start (cs.map fun p => (cargo p).2)).1, Row s b t.job.source.input e.1 k e.2) {es : List Entities.Entry} :
    ∀ q ∈ cs, ∀ n, (cargo q,n) ∈ slotted (front ++ (cs.map cargo ++ back)) → Spot s m b t.job.source.input es q.block.id (k,n) := by
  intro q mq n me
  obtain ⟨i,lt,is⟩ := List.mem_iff_getElem.mp mq
  have long : (RunPacking.pack start (cs.map fun p => (cargo p).2)).1.length = cs.length := by rw [RunPacking.pack_length,List.length_map]
  have mine : (q,(RunPacking.pack start (cs.map fun p => (cargo p).2)).1[i]'(by omega)) ∈
      cs.zip (RunPacking.pack start (cs.map fun p => (cargo p).2)).1 :=
    List.mem_iff_getElem.mpr ⟨i,by simp; omega,by rw [List.getElem_zip,is]⟩
  have whole : (cargo q,(RunPacking.pack start (cs.map fun p => (cargo p).2)).1[i]'(by omega)) ∈ slotted (front ++ (cs.map cargo ++ back)) := by
    unfold slotted
    rw [List.map_append,RunPacking.pack_append,List.zip_append (by simp [RunPacking.pack_length]),← begins,List.map_append,
      RunPacking.pack_append,List.zip_append (by simp [RunPacking.pack_length])]
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    rw [List.map_map]
    refine List.mem_iff_getElem.mpr ⟨i,by simp [RunPacking.pack_length]; omega,?_⟩
    rw [List.getElem_zip,List.getElem_map,is]
    rfl
  rw [one_slot once (x := cargo q) (by simp [cargo]) me whole]
  exact row_spot (rows _ mine)

#print axioms block_spots
end CommonRows
