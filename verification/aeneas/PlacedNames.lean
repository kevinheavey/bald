import ImageNames

/-! All names of a choice together serve their purpose (`Named.Placed`), if each kind of name does. -/
open Aeneas Aeneas.Std Result
namespace PlacedNames
open LinkObjects LinkPlan LinkResolve LinkReference

variable {j : Job} {l : Layout} {ps : List Program}

/-- Unwind records are neither data nor between two names, so the names serve the job with them if they serve the one without. -/
theorem divides {v : Nat} (h : Named.Divides (Named.unframed j) l ps v) : Named.Divides j l ps v := fun p mem plain =>
  h p (List.mem_filter.mpr ⟨mem,by simp [plain.2.2.2]⟩) plain

theorem past {code : Bool} {v : Nat} (h : Named.Past (Named.unframed j) l code v) : Named.Past j l code v := fun p mem r =>
  h p (List.mem_filter.mpr ⟨mem,by
    unfold Named.rests at r
    simp only [Bool.and_eq_true] at r
    exact r.1.2⟩) r

/-- Without writable unwind records, both jobs have the same room for an empty data segment. -/
theorem spare (still : ∀ p ∈ j.parts, p.block.unwind = true → partPermissions p ≠ 6) : Named.spare (Named.unframed j) = Named.spare j := by
  unfold Named.spare Named.unframed
  dsimp only
  rw [List.any_filter]
  congr 2
  rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
  refine exists_congr fun p => and_congr_right fun mem => ?_
  cases u : p.block.unwind with
  | false => simp
  | true => simp [still p mem u]

theorem edges_whole {e : bald_layout_linker_names.ImageEdges} (still : ∀ p ∈ j.parts, p.block.unwind = true → partPermissions p ≠ 6)
    (h : ImageNames.Edges e (Named.unframed j) l ps) : ImageNames.Edges e j l ps where
  code := ⟨past h.code.1,h.code.2⟩
  data := ⟨divides h.data.1,spare still ▸ h.data.2⟩
  bss := ⟨divides h.bss.1,spare still ▸ h.bss.2⟩
  last := ⟨past h.last.1,spare still ▸ h.last.2⟩
  header := h.header

/-- The names that bound a section of the image. -/
theorem spans {x : SectionBounds.Binding} (plain : ∀ p ∈ j.parts, p.block.unwind = true → p.block.id ∉ x.edge.ids)
    (h : Named.Spans (Named.unframed j) l x) : Named.Spans j l x := by
  have same : ((Named.unframed j).parts.filter fun p => x.edge.ids.contains p.block.id) = j.parts.filter fun p => x.edge.ids.contains p.block.id := by
    unfold Named.unframed
    dsimp only
    rw [List.filter_filter]
    refine List.filter_congr fun p mem => ?_
    cases u : p.block.unwind with
    | false => simp
    | true => simpa [u] using plain p mem u
  unfold Named.Spans at h ⊢
  rwa [same] at h

/-- Which names a choice can have. -/
theorem kinds {r : Request} {i : Input} {parts : List Part} {s : Boundaries.Symbol} (mem : s ∈ Boundaries.missing r i parts) :
    s ∈ Boundaries.names ∨ (∃ a, s.kind = .iplt a) ∨ ∃ z, s.kind = .empty z := by
  have mem := (List.mem_filter.mp mem).1
  unfold Boundaries.available at mem
  rcases List.mem_append.mp mem with h | h
  · exact .inl (List.mem_filter.mp h).1
  rcases List.mem_append.mp h with h | h
  · unfold Boundaries.ipltSymbols at h
    split at h
    · cases h
    · refine .inr (.inl ?_)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> exact ⟨_,rfl⟩
  · obtain ⟨z,-,rfl⟩ := List.mem_map.mp h
    exact .inr (.inr ⟨z,rfl⟩)

/-- What Bald gives the names of a choice. -/
structure Given (c : Named.Choice) (e : bald_layout_linker_names.ImageEdges) (ps : List Program) : Prop where
  /-- `ImageNames.value_exact`. -/
  edge : ∀ s ∈ c.symbols, s ∈ Boundaries.names → c.value s = (ImageNames.place e s).val
  /-- A name for the header is used only if a segment loads it. -/
  header : ∀ s ∈ c.symbols, Boundaries.defined ps s = true
  /-- An empty range starts where it ends (`NamedBounds.no_array`). -/
  empty : ∀ s ∈ c.symbols, ∀ t ∈ c.symbols, Named.paired s.kind t.kind = true → c.value s = c.value t
  low : ∀ s ∈ c.symbols, s ∉ Boundaries.names → c.value s < 2^47

/-- **All names together serve their purpose.** -/
theorem placed {r : Request} {c : Named.Choice} (found : Named.Resolves r c j)
    {e : bald_layout_linker_names.ImageEdges} (given : Given c e ps)
    (still : ∀ p ∈ j.parts, p.block.unwind = true → partPermissions p ≠ 6 ∧ ∀ x ∈ c.bounds, p.block.id ∉ x.edge.ids)
    (edges_ : ImageNames.Edges e (Named.unframed j) l ps) (bounds : ∀ x ∈ c.bounds, Named.Spans (Named.unframed j) l x) :
    Named.Placed c j l ps := by
  refine ⟨fun s mem => ⟨given.header s mem,?_⟩,given.empty,fun x mx => spans (fun p mp u => (still p mp u).2 x mx) (bounds x mx)⟩
  obtain ⟨_,_,_,_,_,_,_,_,symbols,_,_⟩ := found
  by_cases known : s ∈ Boundaries.names
  · rw [given.edge s mem known]
    exact ImageNames.serves (edges_whole (fun p mp u => (still p mp u).1) edges_) known (given.header s mem)
  · have low := given.low s mem known
    rcases kinds (symbols ▸ mem) with h | ⟨a,h⟩ | ⟨z,h⟩
    · exact absurd h known
    · unfold Named.Serves; rw [h]; exact low
    · unfold Named.Serves; rw [h]; exact low

#print axioms placed
#print axioms edges_whole
#print axioms spans
#print axioms kinds
end PlacedNames
