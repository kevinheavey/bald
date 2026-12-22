import LinkReferenceEntityImage

/-! Each original local label in a split entry has the same name,
binding and size. Read the new section index and within-entry value
from either the entry's own row or the row of its physical host. -/
namespace LinkReference.Entities
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects Sharing Merge
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {j : Job} {es : List Entry} {p : Part} {out : ByteArray} {sym : Objects.Symbol}

private theorem collected {actual ps kept found a} (m : a ∈ collect actual ps kept found) :
    a ∈ found ∨ a.part ∈ ps := by
  induction ps generalizing kept found with
  | nil => simpa [collect] using m
  | cons x xs ih =>
    rw [collect] at m
    split at m
    · rcases ih m with h | mem
      · rcases List.mem_cons.mp h with rfl | earlier
        · exact .inr List.mem_cons_self
        exact .inl earlier
      exact .inr (List.mem_cons_of_mem _ mem)
    exact (ih m).imp_right (List.mem_cons_of_mem _)

theorem alias_input {actual a} (m : a ∈ aliases j actual) : a.part ∈ j.parts := by
  unfold aliases at m
  split at m
  · contradiction
  have sorted := (collected m).resolve_left (by simp)
  exact (List.mem_filter.mp (List.mem_mergeSort.mp sorted)).1

private theorem unique {ps : List Part} (distinct : (ps.map (·.block.id)).Nodup) {q : Part}
    (left : p ∈ ps) (right : q ∈ ps) (same : p.block.id = q.block.id) : p = q := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨_,r,same.symm⟩))
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨_,l,same⟩))
    exact ih distinct.2 l r

theorem label_row (distinct : (j.parts.map (·.block.id)).Nodup) (part : p ∈ j.parts)
    (ready : Ready j (aliases j)) (file : (image j (aliases j)).dir.Present out)
    (member : sym ∈ p.labels) (chosen : labelMatches j p sym) :
    let xs := aliases j
    let t := tables j xs
    let addr := (atId (placement j xs) p.block.id).address + sym.value
    ∃ s ∈ slots (physical j xs), ∃ i, readSymbol out 8 t.st t.strings i =
      .ok ⟨sym.name,sectionField (s.index+1),sym.info,j.other sym.name sym.info,addr,sym.size⟩ := by
  intro xs t addr
  by_cases copied : p.block.id ∈ xs.map (·.part.block.id)
  · obtain ⟨a,shared,eq⟩ := List.mem_map.mp copied
    have same := unique distinct (alias_input shared) part eq
    subst p
    obtain ⟨s,slot,inside,i,read⟩ := alias_row ready file shared member chosen
    refine ⟨s,slot,i,?_⟩
    simpa only [addr,xs,alias_base ready shared slot inside.1] using read
  have live : p ∈ (physical j xs).parts :=
    List.mem_filter.mpr ⟨part,by simp [copied]⟩
  obtain ⟨s,slot,eq⟩ := slot_for live
  have placed : ((placement j xs).map Base.id).Nodup :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp ready.1.1).1
  have atSlot : atId (placement j xs) p.block.id = s.base := by
    have packed : ((layout (physical j xs)).map Base.id).Nodup :=
      (List.nodup_append.mp (by rw [← List.map_append];exact placed)).1
    have ids : (((slots (physical j xs)).map Slot.base).map Base.id).Nodup := by
      rw [List.map_map]
      exact (List.nodup_append.mp (distinct_slots packed)).1
    rw [← eq]
    apply lookup_base (b := s.base) placed
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨s.part,slot_part slot,lookup_base (b := s.base) ids (List.mem_map_of_mem slot)⟩
  let row := label j sym.name sym.info (s.index+1) addr sym.size
  have present : row ∈ rows j xs := by
    change labelMatchesBy (winners j.forLabels.source.input).find p sym at chosen
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s,slot,?_⟩))
    apply List.mem_append_left
    rw [eq]
    refine List.mem_filterMap.mpr ⟨sym,member,?_⟩
    simp only [chosen,↓reduceIte,row,addr,atSlot]
    rfl
  obtain ⟨i,_,read,_⟩ := symbol_row ready file present
  exact ⟨s,slot,i,read⟩

theorem local_row (safe : Safe j es)
    (ready : Ready (lower j es) (aliases (lower j es)))
    (file : (image (lower j es) (aliases (lower j es))).dir.Present out)
    (part : p ∈ j.parts) (member : sym ∈ p.labels) (localBinding : sym.binding = 0)
    {e : Entry} (cut : e ∈ es) (owner : e.owner = p.block.id) (inside : e.span.has sym.value) :
    let q := lower j es
    let xs := aliases q
    let t := tables q xs
    let addr := (atId (placement q xs) e.id).address + (sym.value-e.span.start)
    ∃ s ∈ slots (physical q xs), ∃ i, readSymbol out 8 t.st t.strings i =
      .ok ⟨sym.name,sectionField (s.index+1),sym.info,0,addr,sym.size⟩ := by
  intro q xs t addr
  let fields := p.block.sites.map (move (oracle j.source.input) es)
  have chunk : e.part p fields ∈ q.parts := by
    refine List.mem_flatMap.mpr ⟨p,part,?_⟩
    have used : e ∈ es.filter (·.owner == p.block.id) := List.mem_filter.mpr ⟨cut,beq_iff_eq.mpr owner⟩
    dsimp only [parts]
    split
    · rename_i empty
      simp only [List.isEmpty_iff] at empty
      rw [empty] at used
      contradiction
    exact List.mem_map_of_mem used
  let row := {sym with value := sym.value-e.span.start}
  have kept : row ∈ (e.part p fields).labels :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨member,inside⟩)
  have binding : row.binding = 0 := localBinding
  have chosen : labelMatches q (e.part p fields) row := by simp [labelMatches,labelMatchesBy,binding]
  have distinct : (q.parts.map (·.block.id)).Nodup := (List.nodup_append.mp safe.2.1).1
  have g : q.other row.name row.info = 0 := ite_eq_left binding
  obtain ⟨s,slot,i,read⟩ := label_row distinct chunk ready file kept chosen
  rw [g] at read
  exact ⟨s,slot,i,read⟩

/-- Entry coalescing can move the end of a load. Use the map of the
resulting image for the generated boundary's actual ELF symbol. -/
theorem boundary_row {r : Request} {p : Boundaries.Plan}
    (resolved : Boundaries.resolveWith r Entities.loadMap = .ok p)
    (ready : Ready (Entities.packed p.job) (aliases (Entities.packed p.job)))
    (file : (image (Entities.packed p.job) (aliases (Entities.packed p.job))).dir.Present out)
    {s : Boundaries.Symbol} (mem : s ∈ p.supplied) :
    let q := Entities.packed p.job
    let t := tables q (aliases q)
    ∃ i, readSymbol out 8 t.st t.strings i =
      .ok ⟨s.name.bytes,shnAbs,16,q.other s.name.bytes 16,Boundaries.value (loads out) s.kind,0⟩ := by
  intro q t
  obtain ⟨ps,parsed,claims⟩ := Boundaries.resolvedWith resolved
  have options : q.options = p.job.options := by
    dsimp only [q]
    rcases packed_cases p.job with same | ⟨same,_⟩ <;> rw [same] <;> rfl
  have assigned : Boundaries.assignment ps s ∈ q.options.definitions := by
    rw [options,options_eq parsed]
    exact List.mem_append_right _ (List.mem_map_of_mem mem)
  have found : assignedLabel q (Boundaries.assignment ps s) ∈ rows q (aliases q) :=
    List.mem_append_right _ (List.mem_map_of_mem assigned)
  obtain ⟨i,_,read,_⟩ := symbol_row ready file found
  have value : Boundaries.value ps s.kind = Boundaries.value (loads out) s.kind := by
    rw [programs_read file]
    exact (claims s mem).2
  refine ⟨i,?_⟩
  rw [← value]
  exact read

end LinkReference.Entities
