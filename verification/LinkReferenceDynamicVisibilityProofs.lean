import LinkReferenceDynamicProofs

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

variable {j : Job} {b : ByteArray} {i : Nat} {e : Export}

theorem exportBinding (c : Certificate j b) (row : j.exports[i]? = some e) :
    ∃ s, c.obj.symbols[j.imports.length+1+i]? = some s ∧ publicRow s ∧
      s.visibility = e.other ∧ s.weak = (e.info / 16 == 2) := by
  obtain ⟨_,_,_,_,_,_,_,pub,_⟩ := c.published
  have mem : j.imports.length+1+i ∈ publicIndices c.obj.symbols := by
    rw [show publicIndices c.obj.symbols = _ from pub]
    exact List.mem_range'.mpr ⟨i,(List.getElem?_eq_some_iff.mp row).1,by omega⟩
  obtain ⟨s,hit,visible⟩ := publicAt mem
  refine ⟨s,hit,visible,?_⟩
  have raw := (searchable c row).1
  unfold Dso.symbols symbolsOf at hit
  simp only [List.getElem?_map,List.indexed,List.getElem?_indexedFrom,raw,
    Option.map_some,Nat.zero_add,Option.some.injEq] at hit
  subst s
  exact ⟨rfl,rfl⟩

theorem protectedBinding (c : Certificate j b) (row : j.exports[i]? = some e)
    (visibility : e.other = 3) :
    ∃ s, c.obj.symbols[j.imports.length+1+i]? = some s ∧ publicRow s ∧
      ∀ scope, resolve scope s = some s.addr := by
  obtain ⟨s,hit,pub,h,_⟩ := exportBinding c row
  rw [visibility] at h
  have defn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pub).1).1
  exact ⟨s,hit,pub,fun scope => binds_locally scope defn (.inr (by omega)) (by omega)⟩

end LinkReference.Dynamic
