import AddressedStage
import GlobalStage
import LocalStage

/-! All that stage 85 needs about symbol values (`AddressedStage.Valued`), from the theorems about each kind of symbol. -/
open Aeneas Aeneas.Std Result
namespace ValuedStage
open LinkObjects LinkPlan LinkResolve LinkReference BaldStage

variable {σ τ ρ : Type} [bald_output_apply_types.Foreign σ] [bald_layout_assign_values.Foreign τ] [bald_layout_assign_values.Calls τ]
  [bald_layout_local_value.Foreign ρ] [bald_layout_local_value.Calls ρ]

/-- What the driver does for local symbols: it calls `visit` for each with the finished tables, and stores the value. -/
structure Locals (d : BaldStage.Demand) (raw : List ByteArray) (s : Sections) (m : Match) (a : Addresses) (g : Plan) (t : Target)
    (l : LocalValues.Tables ρ) : Prop where
  same : LocalStage.Same l s a
  visited : ∀ file sym v, SameUse d raw m file sym v → v.binding = 0 → ∀ c : Defn,
    c.sectionId = v.sect + LinkIndex.stride * m.slots.getD file 0 → c.value = v.value → ∀ n, g.address (g.layout a t) c = some n →
      ∃ (f i : Std.Usize) (obj : LocalValues.Object ρ) (x : bald_layout_local_value.bald_elf_abi.Sym) (w : bald_layout_local_value.bald_input_types.SymbolValue),
        f.val = file ∧ f.val < m.slots.length ∧ obj.elf32 = false ∧ c.value = x.st_value.val ∧
        LocalStage.Described s m a g t l f i obj x c n ∧ LocalValues.Gives l f obj i w ∧ a.values file sym = w.val

/-- **The values of all symbols.** `PlacedNames.placed` gives `placed`, for the names that the linker defines. -/
theorem symbols {d : BaldStage.Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {t : Target} {a : Addresses}
    {c : GlobalValues.Context τ} {opt i ps sizes} {q : Sections} {g : Plan} (bound : Bound d raw us m b opt i ps)
    (input : t.job.source.input = i) (selects : Selects d t) (decoded : Decoded d opt i ps) (scanned : Scanned t)
    (arranged : Arranged d sizes q m b t g) (merged : Merged q m b t g) (numbered : Numbered q m b i)
    (inside : ∀ p ∈ t.job.parts ++ t.tls, p ∈ ps) (files : (m.slots ++ m.note.toList).Nodup)
    (distinct : ((g.layout a t).map Base.id).Nodup) (placed : t.placed (g.layout a t) a.loads)
    -- Globals.
    (names : GlobalStage.Interned d raw us m b) {swept : Nat → Bool} (assigned : GlobalStage.Assigned us b q a c swept)
    (located : GlobalStage.Located us b a c d raw m t g i)
    (live : ∀ file sym s, SameUse d raw m file sym s → s.binding ≠ 0 → t.Uses s.name → GlobalStage.Live us b swept file sym)
    (own : ∀ file sym s g, SameUse d raw m file sym s → b.of us file sym = some g → g.def = .LinkerDefined →
      LinkReserved.ordinary s.name = false)
    -- Local symbols.
    {l : LocalValues.Tables ρ} (locals : Locals d raw q m a g t l)
    -- The entry.
    (start : (LinkResolve.winners i).find (key opt.start.bytes) = some t.job.start)
    {news : List bald_layout_assign_values.bald_input_types.SymbolValue} (entered : GlobalStage.Entered b a news opt.start.bytes)
    (finals : ∀ file sym (n : Nat) g v, b.of us file sym = some g → b.globals[n]? = some g → news[n]? = some v → a.values file sym = v.val)
    {file sym s} (use : SameUse d raw m file sym s) (global : s.binding ≠ 0) (named : s.name = opt.start.bytes)
    (stays : GlobalStage.Live us b swept file sym) {p : Part} (mp : p ∈ t.job.parts) (at_ : p.block.id = t.job.start.sectionId)
    (whole : ∀ e ∈ g.entries, e.owner ≠ p.block.id) : AddressedStage.Valued d raw m a t g := by
  subst input
  have sited := sited selects
  refine ⟨placed,fun f k v used c is n gives => ?_,GlobalStage.missing bound rfl sited scanned assigned live own,?_⟩
  · by_cases local_ : v.binding = 0
    · rw [ite_eq_left local_] at is
      obtain ⟨f',i,obj,x,w,-,here,elf,value,described,run,stored⟩ := locals.visited f k v used local_ c is.1 is.2 n gives
      rw [stored]
      exact LocalStage.value sited scanned arranged merged numbered files distinct locals.same elf here value described gives run
    · rw [ite_eq_right local_] at is
      exact GlobalStage.values bound rfl selects decoded scanned arranged merged numbered inside names assigned located live f k v used local_ is.1 c
        is.2 n gives
  · have win : oracle t.job.source.input (key s.name) = some t.job.start := by
      rw [named,← start]
      exact (congrFun (lookup_oracle _) _).symm
    have mem := inside p (List.mem_append_left _ mp)
    have kept := has_place selects decoded rfl inside (.inl ⟨p,List.mem_append_left _ mp,at_⟩) win
    exact GlobalStage.entry bound rfl selects decoded scanned arranged merged numbered inside names assigned located start use global named stays
      (GlobalStage.taken bound names entered finals use global named win mem at_ kept) mp at_ whole

#print axioms symbols
end ValuedStage
