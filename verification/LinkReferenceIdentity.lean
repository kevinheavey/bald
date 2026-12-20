import LinkReferenceWinners

/-! Matching a section to a selected file must respect physical identity.
An unreferenced member can have exactly the declarations of a regular
object, including no declarations at all. -/
namespace LinkObjects
open LinkResolve

theorem Sources.position {reg arc setting i} (h : Sources reg arc setting i)
    {n : Nat} {o : Object} (atRow : (i.regular ++ i.archive)[n]? = some o) :
    (n < (assignments setting).length ∧ o.fileSlot = none) ∨
      ((assignments setting).length ≤ n ∧ o.fileSlot = some (n - (assignments setting).length)) := by
  obtain ⟨os,left,right,len,rows⟩ := h
  rw [left,right,List.append_assoc,List.take_append_drop] at atRow
  by_cases before : n < (assignments setting).length
  · rw [List.getElem?_append_left before] at atRow
    refine .inl ⟨before,?_⟩
    have m := List.mem_of_getElem? atRow
    cases setting <;> simp [assignments] at m
    subst o
    rfl
  have le := Nat.le_of_not_lt before
  rw [List.getElem?_append_right le] at atRow
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atRow
  rw [len] at bound
  obtain ⟨obj,_,yes,_,_,decl⟩ := rows _ _ (List.getElem?_eq_getElem bound)
  rw [atRow] at yes
  cases yes
  exact .inr ⟨le,decl.fileSlot⟩

theorem Sources.unique {reg arc setting i} (h : Sources reg arc setting i)
    {n m : Nat} {x y : Object} (a : (i.regular ++ i.archive)[n]? = some x)
    (b : (i.regular ++ i.archive)[m]? = some y) (eq : x.fileSlot = y.fileSlot) : n = m := by
  have size : (assignments setting).length ≤ 1 := by cases setting <;> simp [assignments]
  rcases h.position a with ⟨l,e⟩ | ⟨l,e⟩ <;> rcases h.position b with ⟨r,f⟩ | ⟨r,f⟩ <;>
    simp [e,f] at eq <;> omega

theorem Sources.disjoint {reg arc setting i} (h : Sources reg arc setting i)
    {o : Object} (member : o ∈ i.archive) : o ∉ i.regular := by
  intro present
  obtain ⟨n,a⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨m,b⟩ := List.mem_iff_getElem?.mp member
  have lt := (List.getElem?_eq_some_iff.mp a).choose
  have left : (i.regular ++ i.archive)[n]? = some o := by
    rwa [List.getElem?_append_left lt]
  have right : (i.regular ++ i.archive)[i.regular.length + m]? = some o := by
    rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  have := h.unique left right rfl
  omega

theorem extracted {reg arc os : List Object} {o : Object}
    (trace : Trace reg arc os) (mem : o ∈ os) (absent : o ∉ reg) :
    ∃ k, Provides k o := by
  induction trace with
  | stop => exact False.elim (absent mem)
  | @step live pool x result pull _ ih =>
    by_cases eq : o = x
    · subst x
      obtain ⟨r,_,provides,_⟩ := pull
      exact ⟨r.key,provides⟩
    exact ih mem (by simp [absent,eq])

theorem Sources.unprovided {reg arc setting i} (h : Sources reg arc setting i)
    {o : Object} (member : o ∈ i.archive) (empty : o.defs = []) : o ∉ select i := by
  intro selected
  obtain ⟨_,d,mem,_⟩ := extracted ((select_exact i _).mp rfl) selected (h.disjoint member)
  simp [empty] at mem

end LinkObjects

namespace LinkReference
open LinkResolve LinkObjects LinkPlan

theorem absent_parts {r : Request} {j : Job} (ok : prepare r = .ok j)
    {o : Object} (member : o ∈ j.source.input.archive) (empty : o.defs = [])
    {p : Part} (part : p ∈ j.parts) : p.block.object ≠ o := by
  obtain ⟨_,_,inputs⟩ := input_declarations ok
  obtain ⟨_,_,blocks,_⟩ := prepared ok
  have present := List.mem_map_of_mem (f := Part.block) part
  rw [blocks] at present
  have selected := (List.mem_filter.mp present).1
  have belongs := (List.mem_filter.mp selected).2
  intro eq
  exact inputs.unprovided member empty (eq ▸ (of_decide_eq_true belongs).1)

end LinkReference
