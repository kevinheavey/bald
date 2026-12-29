import WasmLinkWritten
import WasmLinkMeaning

/-! What a linker has to show for `__wasm_call_ctors`: the constructors of the live
files by priority, and the code that calls them. -/
namespace WasmLink.Meaning
open CoreLink

/-- Leaving elements out before or after a stable sort is the same. -/
theorem filter_mergeSort (n : α → Nat) (p : α → Bool) : ∀ l : List α,
    (l.mergeSort fun a b => decide (n a ≤ n b)).filter p = (l.filter p).mergeSort fun a b => decide (n a ≤ n b)
  | [] => by simp
  | a::l => by
    have trans : ∀ a b c : α, decide (n a ≤ n b) = true → decide (n b ≤ n c) = true → decide (n a ≤ n c) = true := by
      intro a b c; simp only [decide_eq_true_eq]; omega
    have total : ∀ a b : α, (decide (n a ≤ n b) || decide (n b ≤ n a)) = true := by
      intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    obtain ⟨l1, l2, e, e', before⟩ := List.mergeSort_cons trans total a l
    have sorted := List.pairwise_mergeSort trans total (a::l)
    rw [e] at sorted ⊢
    have after : ∀ b ∈ l2, n a ≤ n b := fun b m => by
      simpa using List.rel_of_pairwise_cons (List.pairwise_append.mp sorted).2.1 m
    have ih := filter_mergeSort n p l
    rw [e', List.filter_append] at ih
    cases h : p a with
    | false => simp [h, ih]
    | true =>
      obtain ⟨m1, m2, f, f', before'⟩ := List.mergeSort_cons trans total a (l.filter p)
      have sorted' := List.pairwise_mergeSort trans total (a::l.filter p)
      rw [f] at sorted'
      have after' : ∀ b ∈ m2, n a ≤ n b := fun b m => by
        simpa using List.rel_of_pairwise_cons (List.pairwise_append.mp sorted').2.1 m
      rw [List.filter_cons_of_pos h, f, List.filter_append, List.filter_cons_of_pos h]
      have cut : ∀ {x y : List α}, (∀ b ∈ x, ¬ n a ≤ n b) → (∀ b ∈ y, n a ≤ n b) →
          (x++y).filter (fun b => !decide (n a ≤ n b)) = x ∧ (x++y).filter (fun b => decide (n a ≤ n b)) = y := by
        intro x y hx hy
        rw [List.filter_append, List.filter_append, List.filter_eq_self.mpr (by simpa using hx), List.filter_eq_nil_iff.mpr (by simpa using hy),
          List.filter_eq_nil_iff.mpr (by simpa using hx), List.filter_eq_self.mpr (by simpa using hy)]
        simp
      have one := cut (x := l1.filter p) (y := l2.filter p) (fun b m => by simpa using before b (List.mem_filter.mp m).1)
        (fun b m => after b (List.mem_filter.mp m).1)
      have two := cut (x := m1) (y := m2) (fun b m => by simpa using before' b m) after'
      rw [ih, f'] at one
      rw [← one.1, ← one.2, two.1, two.2]

/-- The constructors that file `f` lists, with their priorities. -/
def Link.listing (l : Link) (f : Nat) : List (Nat × Row) :=
  ((l.files[f]?.map (·.inits)).getD []).filterMap fun (priority, s) =>
    if l.lists (f, s) then some (priority, f, s) else none

/-- It is enough to sort the constructors of live files. -/
theorem Link.running_eq (l : Link) (live : List Nat) :
    l.running live = (((l.listed.filter live.contains).flatMap l.listing).mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2) := by
  have same : l.constructors = ((l.listed.flatMap l.listing).mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2) := rfl
  rw [Link.running, same, List.filter_map, filter_mergeSort (fun a : Nat × Row => a.1)]
  congr 2
  induction l.listed with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    have each : (l.listing f).filter ((fun r : Row => live.contains r.1) ∘ (·.2)) = if live.contains f then l.listing f else [] := by
      have mine : ∀ x ∈ l.listing f, x.2.1 = f := by
        intro x m
        obtain ⟨c, _, h⟩ := List.mem_filterMap.mp m
        by_cases k : l.lists (f, c.2) = true
        · simp only [k, ite_true, Option.some.injEq] at h
          rw [← h]
        · simp [k] at h
      split
      · rename_i h
        exact List.filter_eq_self.mpr fun x m => by simpa [mine x m] using h
      · rename_i h
        exact List.filter_eq_nil_iff.mpr fun x m => by simpa [mine x m] using h
    rw [each]
    split <;> simp

/-- If each constructor has its code, all of them have it, one after the other. -/
theorem Link.construction_calls {l : Link} {im : Image} {stub : Row → Option Nat} {calls : List α} {code : α → List Op}
    (each : (l.running im.live).map (l.construct im stub) = calls.map fun c => some (code c)) :
    l.construction im stub = some (calls.flatMap code) := by
  have go : ∀ {rs : List Row} {calls : List α}, rs.map (l.construct im stub) = calls.map (fun c => some (code c)) →
      rs.mapM (l.construct im stub) = some (calls.map code) := by
    intro rs
    induction rs with
    | nil => intro calls h; cases calls <;> simp_all
    | cons r rs ih =>
      intro calls h
      cases calls with
      | nil => simp at h
      | cons c calls =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp [List.mapM_cons, h.1, ih h.2]
  rw [Link.construction, go each]
  simp [List.flatMap]

/-- A command is right if its code runs the constructors when there are any, then the function, then the destructors. -/
theorem Link.isCommand {l : Link} {im : Image} {t : Thing} {type : FuncType} {before after : Option Nat} {n : Nat}
    (constructs : match before with | some c => im.at (.made "__wasm_call_ctors") = some c | none => l.running im.live = [])
    (target : im.at t = some n)
    (ends : l.destructors.map im.at = after.map some) :
    l.IsCommand im t type ((before.map Op.call).toList++(List.range type.params.length).map .localGet++[.call n]++(after.map Op.call).toList) := by
  refine ⟨_, _, _, rfl, ?_, ⟨n, target, rfl⟩, ?_⟩
  · cases before with
    | none => exact .inl ⟨constructs, rfl⟩
    | some c => exact .inr ⟨c, constructs, rfl⟩
  · cases h : l.destructors <;> cases after <;> simp only [h, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at ends ⊢
    · rfl
    · exact ⟨_, ends, rfl⟩

end WasmLink.Meaning
