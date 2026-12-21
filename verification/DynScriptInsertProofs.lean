import DynScriptInsert

namespace Relr.Dynamic.Script.Insert

theorem name_match {x : Merge.Input} {s : Selector} (ok : accepts x (.select s)) :
    acceptsName (spelling x) (.select s) := by
  simp only [accepts] at ok
  split at ok
  · exact ok
  · rename_i f paths _
    obtain ⟨_,_,_,_,pair,mem,hit,_⟩ := (FileFilter.test_iff ..).mp ok
    exact List.any_eq_true.mpr ⟨_,List.snd_mem_of_mem_indexed mem,hit⟩
  · exact ((Bool.and_eq_true ..).mp ok).2

/-- Every eligible input stays eligible once its output has moved. -/
theorem retained {xs : List Merge.Input} {s : Selector} {x : Merge.Input}
    (mem : x ∈ xs) (ok : accepts x (.select s)) :
    accepts x (restrictTo xs (.select s)) := by
  apply (Bool.and_eq_true ..).mpr
  exact ⟨List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,ok⟩)),name_match (s := s) ok⟩

theorem locked {xs : List Merge.Input} {s : Selector} {x : Merge.Input}
    (unique : ∀ y ∈ xs, slot y = slot x → y = x) :
    accepts x (restrictTo xs (.select s)) ↔ x ∈ xs ∧ accepts x (.select s) :=
  ⟨eligible unique,fun h => retained h.1 h.2⟩

end Relr.Dynamic.Script.Insert
