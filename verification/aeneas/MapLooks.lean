import Aeneas
/-! Hash maps as Aeneas models them: what a map says of a key after an insertion or a removal. -/
open Aeneas Aeneas.Std Result
namespace MapLooks

/-- What a map says of a key. -/
def look {K V : Type} [DecidableEq K] (m : std.collections.hash.map.HashMap K V) (k : K) : Option V := (m.entries.find? fun e => decide (k = e.1)).map (·.2)

theorem look_push {K V : Type} [DecidableEq K] (m : std.collections.hash.map.HashMap K V) (k j : K) (v : V) :
    look ⟨(k,v) :: m.entries⟩ j = if j = k then some v else look m j := by
  unfold look
  by_cases h : j = k <;> simp [h]

/-- Taking the entries of a key out of a map. -/
theorem look_without {K V : Type} [DecidableEq K] (m : std.collections.hash.map.HashMap K V) (k j : K) :
    look ⟨m.entries.filter fun e => decide (k ≠ e.1)⟩ j = if j = k then none else look m j := by
  unfold look
  rw [List.find?_filter]
  by_cases x : j = k
  · subst x
    simp only [ite_true,Option.map_eq_none_iff,List.find?_eq_none]
    intro e _
    by_cases y : j = e.1 <;> simp [y]
  · simp only [x,ite_false]
    congr 2
    funext e
    by_cases y : j = e.1
    · subst y; simp [Ne.symm x]
    · simp [y]

/-- The loop that removes the entries of a key. -/
theorem filtered {K V : Type} [DecidableEq K] (eq : K → K → Result Bool) (k : K) (same : ∀ x, eq k x = ok (decide (k = x))) (l : List (K × V)) :
    l.foldrM (fun e es => do let b ← eq k e.1; ok (if b then es else e :: es)) [] = ok (l.filter fun e => decide (k ≠ e.1)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldrM_cons,ih]
    by_cases x : k = e.1
    · rw [List.filter_cons_of_neg (by simp [x])]
      simp only [bind_ok,same]
      simp [x]
    · rw [List.filter_cons_of_pos (by simp [x])]
      simp only [bind_ok,same]
      simp [x]

/-- Finding a key, if the equality of keys is exact. -/
theorem found {K V : Type} [DecidableEq K] (eq : core.cmp.Eq K) (m : std.collections.hash.map.HashMap K V) (k : K) (same : ∀ x, eq.partialEqInst.eq k x = ok (decide (k = x))) :
    std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m.entries = ok (look m k) :=
  std.collections.hash.map.HashMap.get.spec _ _ m k id (fun _ _ => rfl) same

/-- The entry of a key: the one that is there, or room for a new one. -/
theorem entered {K V : Type} [DecidableEq K] (eq : core.cmp.Eq K) (m : std.collections.hash.map.HashMap K V) (k : K) (same : ∀ x, eq.partialEqInst.eq k x = ok (decide (k = x))) :
    (∃ n j v, look m k = some v ∧ m.entries[n]? = some (j,v) ∧ m.entry eq k = ok (.Occupied ⟨m.entries,n⟩,fun e => ⟨e.entries⟩)) ∨
      look m k = none ∧ m.entry eq k = ok (.Vacant ⟨m.entries,k⟩,fun e => ⟨e.entries⟩) := by
  simp only [std.collections.hash.map.HashMap.entry,std.collections.hash.map.place.spec eq k _ same]
  cases at_ : m.entries.findIdx? (fun e => decide (k = e.1)) with
  | none => exact .inr ⟨by simpa [look] using at_,by rw [bind_tc_ok]⟩
  | some n =>
    obtain ⟨lt,here,before⟩ := List.findIdx?_eq_some_iff_getElem.1 at_
    have first : m.entries.find? (fun e => decide (k = e.1)) = some m.entries[n] :=
      List.find?_eq_some_iff_getElem.2 ⟨here,n,lt,rfl,fun j small => by simpa using before j small⟩
    exact .inl ⟨n,m.entries[n].1,m.entries[n].2,by simp [look,first],List.getElem?_eq_getElem lt,by rw [bind_tc_ok]⟩

end MapLooks
