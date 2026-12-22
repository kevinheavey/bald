import LinkReferenceMergeProofs

/-! Read the published name, section, address, size and visibility of
each retained label on an omitted copy from the actual ELF table. -/
namespace LinkReference.Merge
open LinkObjects LinkPlan Relr.Elf Relr.Elf.Objects Sharing
set_option maxRecDepth 4096

variable {j : Job} {xs : List Alias} {b : ByteArray}

theorem symbol_row (ready : Ready j xs) (file : (image j xs).dir.Present b)
    {s : Symbol} (mem : s ∈ rows j xs) :
    let t := tables j xs
    ∃ i, t.symbols[i]? = some s ∧ readSymbol b 8 t.st t.strings i = .ok s.raw ∧
      number b (t.symoff+i*24+5) 1 = s.other := by
  intro t
  have tail : s ∈ t.symbols.tail := by
    simp only [t,tables,uniqueGlobals,List.tail_cons,List.mem_append,List.mem_filter,
      List.mem_eraseDups,decide_eq_true_eq]
    exact (Nat.lt_or_ge s.info 16).imp (fun h => ⟨mem,h⟩) (fun h => ⟨mem,h⟩)
  have m := List.mem_of_mem_tail tail
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp m
  have cells : Present b t.cells := (Present.append file.2).2
  have space : t.shoff ≤ b.size := by rw [file.1]; exact Nat.le_add_right ..
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,names,_⟩ := ready
  have read := OutputTables.symbol_row cells space pos (.inl (List.mem_map_of_mem tail)) (names s m)
  exact ⟨i,pos,read.1,read.2.2⟩

/-- Recomputing the load map after pooling also changes the value
published in each generated absolute row. -/
theorem boundary_row {r : Request} {p : Boundaries.Plan}
    (resolved : Boundaries.resolveWith r loadMap = .ok p)
    (ready : Ready p.job (aliases p.job)) (file : (image p.job (aliases p.job)).dir.Present b)
    {s : Boundaries.Symbol} (mem : s ∈ p.supplied) :
    let t := tables p.job (aliases p.job)
    ∃ i, readSymbol b 8 t.st t.strings i =
      .ok ⟨s.name.bytes,shnAbs,16,p.job.other s.name.bytes 16,Boundaries.value (loads b) s.kind,0⟩ := by
  obtain ⟨ps,parsed,claims⟩ := Boundaries.resolvedWith resolved
  have assigned : Boundaries.assignment ps s ∈ p.job.options.definitions := by
    rw [options_eq parsed]
    exact List.mem_append_right _ (List.mem_map_of_mem mem)
  have found : assignedLabel p.job (Boundaries.assignment ps s) ∈ rows p.job (aliases p.job) :=
    List.mem_append_right _ (List.mem_map_of_mem assigned)
  obtain ⟨i,_,read,_⟩ := symbol_row ready file found
  have value : Boundaries.value ps s.kind = Boundaries.value (loads b) s.kind := by
    rw [programs_read file]
    exact (claims s mem).2
  refine ⟨i,?_⟩
  rw [← value]
  exact read

theorem alias_base (ready : Ready j xs) {a : Alias} (shared : a ∈ xs)
    {s : Slot} (slot : s ∈ slots (physical j xs)) (host : s.part.block.id = a.host.block.id) :
    atId (placement j xs) a.part.block.id =
      ⟨a.part.block.id,s.base.address + a.shift,s.base.file + a.shift⟩ := by
  have distinct : ((placement j xs).map Base.id).Nodup :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp ready.1.1).1
  have placed : a.base (layout (physical j xs)) ∈ placement j xs :=
    List.mem_append_right _ (List.mem_map_of_mem shared)
  have packed : ((layout (physical j xs)).map Base.id).Nodup := by
    rw [placement,List.map_append] at distinct
    exact (List.nodup_append.mp distinct).1
  have found : atId (placement j xs) a.part.block.id = a.base (layout (physical j xs)) :=
    lookup_base distinct placed
  rw [found,Alias.base,← host,address_of_nodup packed slot]

theorem alias_row (ready : Ready j xs) (file : (image j xs).dir.Present b)
    {a : Alias} (shared : a ∈ xs) {sym : Objects.Symbol} (labelled : sym ∈ a.part.labels)
    (chosen : labelMatches j a.part sym) :
    let t := tables j xs
    ∃ s ∈ slots (physical j xs), Occupies a s ∧
      ∃ i, readSymbol b 8 t.st t.strings i =
        .ok ⟨sym.name,sectionField (s.index+1),sym.info,j.other sym.name sym.info,
          s.base.address + a.shift + sym.value,sym.size⟩ := by
  intro t
  let addr := (atId (placement j xs) a.part.block.id).address + sym.value
  have hosts : ∀ a ∈ xs, ∃ s ∈ slots (physical j xs), Occupies a s := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := ready
    exact h
  obtain ⟨s,slot,inside⟩ := hosts a shared
  have id := inside.1
  let row := label j sym.name sym.info (s.index+1) addr sym.size
  have present : row ∈ rows j xs := by
    change labelMatchesBy (LinkResolve.winners j.forLabels.source.input).find a.part sym at chosen
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s,slot,?_⟩))
    refine List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a,List.mem_filter.mpr ⟨shared,beq_iff_eq.mpr id.symm⟩,?_⟩)
    exact List.mem_filterMap.mpr ⟨sym,labelled,by simp only [chosen,↓reduceIte];rfl⟩
  obtain ⟨i,_,read,_⟩ := symbol_row ready file present
  have value : addr = s.base.address + a.shift + sym.value := by
    simp only [addr,alias_base ready shared slot id]
  refine ⟨s,slot,inside,i,?_⟩
  rw [← value]
  exact read

end LinkReference.Merge
