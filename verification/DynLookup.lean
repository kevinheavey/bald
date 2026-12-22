import IndexedList
import DynGroup

namespace Relr.Dynamic

/-- Even when the two hash chains enumerate aliases in different orders,
every selected global definition is reachable by both lookups at the
exact dynsym index used in resolution. -/
theorem public_indexed {os : List Dso} {s : Symbol}
    (mem : s ∈ scopeOf os) (visible : publicRow s) :
    ∃ o ∈ os, ∃ i, o.symbols[i]? = some s ∧
      ∃ ts, HashIndex.decode o.src.bytes o.dir.ss o.dir.ts = .ok (o.raw.length,ts) ∧
        ts ≠ [] ∧ ∀ t ∈ ts, i ∈ t.candidates (o.raw.map DynSym.name)
          (publicIndices o.symbols) s.name := by
  obtain ⟨o,ho,hs⟩ := List.mem_flatMap.mp mem
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hs
  obtain ⟨ts,decoded,nonempty,exact⟩ := (indexed o).lookup
  refine ⟨o,ho,i,hi,ts,decoded,nonempty,?_⟩
  intro t ht
  apply (exact t ht s.name i).mpr
  constructor
  · exact List.mem_filterMap.mpr ⟨(i,s), List.mk_mem_indexed_iff_getElem?.mpr hi,
      by simp [visible]⟩
  · have names : o.symbols.map Symbol.name = o.raw.map DynSym.name := by
      change (symbolsOf o.src o.dir o.vers o.raw).map Symbol.name = _
      rw [symbolsOf,List.map_map]
      change o.raw.indexed.map (DynSym.name ∘ Prod.snd) = _
      rw [← List.map_map,List.indexed_map_snd]
    simp [← names,List.getElem?_map,hi]

theorem winner_indexed_with {dw : Bool} {os : List Dso} {ref s : Symbol}
    (selected : SelectedWith dw (scopeOf os) ref s) :
    ∃ o ∈ os, ∃ i, o.symbols[i]? = some s ∧
      ∃ ts, HashIndex.decode o.src.bytes o.dir.ss o.dir.ts = .ok (o.raw.length,ts) ∧
        ts ≠ [] ∧ ∀ t ∈ ts, i ∈ t.candidates (o.raw.map DynSym.name)
          (publicIndices o.symbols) ref.name := by
  obtain ⟨mem,same,defn,vis,external⟩ := selected_visible_with dw _ _ _ selected
  rw [← same]
  exact public_indexed mem (by simp [publicRow,defn,vis,external])

theorem winner_indexed {os : List Dso} {ref s : Symbol}
    (selected : Selected (scopeOf os) ref s) :
    ∃ o ∈ os, ∃ i, o.symbols[i]? = some s ∧
      ∃ ts, HashIndex.decode o.src.bytes o.dir.ss o.dir.ts = .ok (o.raw.length,ts) ∧
        ts ≠ [] ∧ ∀ t ∈ ts, i ∈ t.candidates (o.raw.map DynSym.name)
          (publicIndices o.symbols) ref.name :=
  winner_indexed_with selected

end Relr.Dynamic
