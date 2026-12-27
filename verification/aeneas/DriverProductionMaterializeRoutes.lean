import LinkRoutes

/-! The direct object arm of materialize_selected_raw and the eager arm of
materialize_pre_indexed both retain (original index, object). Test the flag
after enumeration. Only successful expansion can supply this input list. -/
namespace DriverProductionMaterialize

variable {α β : Type}

/-- Project the eager work items and their original file_indices in one pass. -/
def selected (rows : List ((α × Bool) × Nat)) := rows.filterMap fun ((x,b),i) =>
  if b then some (i,x) else none

def kept (xs : List α) (live : List Bool) (start := 0) :=
  selected ((xs.zip live).zipIdx start)

theorem exact_lengths (xs : List α) (live : List Bool) :
    (xs.zip live).length = xs.length ∧ (xs.zip live).length = live.length ↔
      xs.length = live.length := by
  rw [List.length_zip]
  omega

theorem kept_length {xs : List α} {live : List Bool} (same : xs.length = live.length)
    (start : Nat) : (kept xs live start).length = live.count true := by
  induction xs generalizing live start with
  | nil =>
    cases live with
    | nil => rfl
    | cons => simp at same
  | cons x xs ih =>
    cases live with
    | nil => simp at same
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at same
      cases b <;> simp [kept, selected, List.zipIdx_cons] at *
      all_goals exact ih same (start + 1)

theorem kept_map (f : α → β) (xs : List α) (live : List Bool) (start : Nat) :
    kept (xs.map f) live start = (kept xs live start).map (fun (i,x) => (i,f x)) := by
  induction xs generalizing live start with
  | nil => rfl
  | cons x xs ih =>
    cases live with
    | nil => rfl
    | cons b bs =>
      have tail := ih bs (start + 1)
      cases b <;> simp [kept, selected] at tail ⊢ <;> exact tail

/-- The order in the mask alone determines file_indices, even for aliases. -/
theorem indices {xs : List α} {live : List Bool} (same : xs.length = live.length)
    (start : Nat) :
    (kept xs live start).map Prod.fst =
      ((live.zipIdx start).filter Prod.fst).map Prod.snd := by
  induction xs generalizing live start with
  | nil =>
    cases live with
    | nil => rfl
    | cons => simp at same
  | cons x xs ih =>
    cases live with
    | nil => simp at same
    | cons b bs =>
      have tail := ih (Nat.succ.inj same) (start + 1)
      cases b <;> simp [kept, selected] at tail ⊢ <;> exact tail

theorem all_live (xs : List α) (start : Nat) :
    kept xs (List.replicate xs.length true) start = (xs.zipIdx start).map Prod.swap := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (start + 1)
    simp [kept, selected, List.replicate_succ] at tail ⊢
    exact tail

theorem kept_iff {xs : List α} {live : List Bool} {i x} :
    (i,x) ∈ kept xs live ↔ xs[i]? = some x ∧ live[i]? = some true := by
  unfold kept selected
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨y,b⟩,j⟩,mem,h⟩
    cases b with
    | false => cases h
    | true =>
      cases h
      exact List.getElem?_zip_eq_some.mp (List.mem_zipIdx_iff_getElem?.mp mem)
  · intro h
    exact ⟨((x,true),i), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr h), rfl⟩

/-- Recover the call for an occurrence, without assuming distinct paths or bytes. -/
theorem expanded_at {work : α → Option β} {xs : List α} {ys : List β}
    (run : xs.mapM work = some ys) :
    xs.length = ys.length ∧ ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ work x = some y := by
  induction xs generalizing ys with
  | nil =>
    cases run
    simp
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at run
    obtain ⟨y,first,tail,rest,rfl⟩ := run
    obtain ⟨len,at_⟩ := ih rest
    refine ⟨congrArg Nat.succ len,?_⟩
    rintro (_ | i) z h
    · cases h
      exact ⟨x,rfl,first⟩
    · exact at_ i z h

variable {T : LinkRoutes.Types}

/-- Instantiate with the root's object field. The raw record can carry
path and bytes as well, without either being a key for the object. -/
def projecting (c : LinkRoutes.Calls T) (object : T.Raw → T.Object) : LinkRoutes.Calls T :=
  { c with parse := fun r => some (object r) }

theorem parse_raw (c : LinkRoutes.Calls T) (object : T.Raw → T.Object) (raw : List T.Raw) :
    raw.mapM (projecting c object).parse = some (raw.map object) :=
  List.mapM_pure (m := Option) (f := object)

theorem projected (c : LinkRoutes.Calls T) (object : T.Raw → T.Object)
    (xs : List T.Raw) (live : List Bool) :
    ((kept xs live).map Prod.snd).mapM (projecting c object).parse =
      some ((kept (xs.map object) live).map Prod.snd) := by
  rw [parse_raw, kept_map, List.map_map, List.map_map]
  rfl

/-- Propagate failure even at a dead occurrence. A failed expansion never
delivers a shorter vector to zip. -/
theorem failed {work : α → Option β} {xs : List α} {x : α}
    (mem : x ∈ xs) (bad : work x = none) : xs.mapM work = none := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [bad]; rfl
    · rw [ih rest]; cases work y <;> rfl

#print axioms exact_lengths
#print axioms kept_length
#print axioms kept_map
#print axioms indices
#print axioms all_live
#print axioms kept_iff
#print axioms expanded_at
#print axioms parse_raw
#print axioms projected
#print axioms failed

end DriverProductionMaterialize
