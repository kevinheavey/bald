import LinkReferenceDynamic
import DynTlsElf
import DynSearch

/-! Lookup can find a protected export. Resolving the definition's
own symbol row always selects its own address, regardless of scope. -/
namespace LinkReference.Dynamic
open Relr.Dynamic

theorem publicAt {syms : List Relr.Dynamic.Symbol} {i : Nat} (mem : i ∈ publicIndices syms) :
    ∃ s, syms[i]? = some s ∧ publicRow s := by
  obtain ⟨⟨n,s⟩,hit,h⟩ := List.mem_filterMap.mp mem
  simp only at h
  split at h
  · cases h
    exact ⟨s,List.mk_mem_indexed_iff_getElem?.mp hit,by assumption⟩
  · contradiction

end LinkReference.Dynamic
