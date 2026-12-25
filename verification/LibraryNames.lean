import LibraryStage

/-! Which symbol answers to a name. -/
namespace SystemLink.Stages
open Std

private theorem insert_all (s : SharedSymbol) (n : String) : ∀ (xs : List String) (m : HashMap String SharedSymbol),
    (xs.foldl (init := m) fun all n => all.insertIfNew n s)[n]? = m[n]?.or (if n ∈ xs then some s else none)
  | [], m => by simp
  | x :: xs, m => by
    rw [List.foldl_cons,insert_all s n xs,HashMap.getElem?_insertIfNew]
    by_cases h : x = n
    · subst h
      by_cases k : x ∈ m
      · obtain ⟨v,hv⟩ : ∃ v, m[x]? = some v := ⟨m[x],HashMap.getElem?_eq_some_getElem k⟩
        simp [k]
      · simp [k]
    · simp [h,show ¬ n = x from fun e => h e.symm]

/-- The first symbol that answers to a name. -/
theorem firsts_get (f : SharedFile) (n : String) : (firsts f)[n]? = f.symbols.toList.find? fun s => n ∈ answers s := by
  unfold firsts
  rw [← Array.foldl_toList]
  suffices all : ∀ (xs : List SharedSymbol) (m : HashMap String SharedSymbol),
      (xs.foldl (init := m) fun all s => (answers s).foldl (init := all) fun all n => all.insertIfNew n s)[n]? =
        m[n]?.or (xs.find? fun s => n ∈ answers s) by
    rw [all]; simp
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons x xs ih =>
    intro m
    rw [List.foldl_cons,ih,insert_all,List.find?_cons,Option.or_assoc]
    by_cases h : n ∈ answers x <;> simp [h]

#print axioms firsts_get
end SystemLink.Stages
