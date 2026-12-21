import LinkGuardAgreement

namespace LinkGuard
open LinkObjects
open LinkReference

inductive Matches : State → List Edit → List (ResultOf Image) → State → Prop where
  | nil (s) : Matches s [] [] s
  | failed {s e es msg xs t}
      (bad : repair s e = .error msg) (same : fresh e = .error msg)
      (tail : Matches s es xs t) : Matches s (e::es) (.error msg::xs) t
  | published {s e es j u b xs t}
      (made : repair s e = .ok u) (same : fresh e = .ok b)
      (ok : Installed s e j u b)
      (tail : Matches (advance s (.ok u)) es xs t) :
      Matches s (e::es) (.ok u::xs) t

/-- Arbitrary sequences of proposals, including stale or malformed
ones, are allowed. A sparse fallback becomes the predecessor for the
next native operation, exactly as a native success would. -/
theorem histories (s : State) (es : List Edit) :
    Matches s es (run s es).1 (run s es).2 := by
  induction es generalizing s with
  | nil => exact .nil _
  | cons e es ih =>
    have h := correct s e
    rw [run]
    generalize made : repair s e = a at h ⊢
    generalize same : fresh e = b at h
    cases h with
    | refused msg => exact .failed made same (ih s)
    | installed ok => exact .published made same ok (ih _)

theorem append (s : State) (xs ys : List Edit) :
    run s (xs ++ ys) = ((run s xs).1 ++ (run (run s xs).2 ys).1,(run (run s xs).2 ys).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append,run,ih]

theorem rollback (s : State) (xs ys : List Edit)
    (bad : ∀ e ∈ ys, ∃ msg, fresh e = .error msg) :
    (run s (xs ++ ys)).2 = (run s xs).2 := by
  rw [append]
  suffices ∀ t, (run t ys).2 = t from this _
  induction ys with
  | nil => exact fun _ => rfl
  | cons e es ih =>
    intro t
    obtain ⟨msg,err⟩ := bad e (by simp)
    rw [run,(error_iff (s := t)).mpr err]
    exact ih (fun x m => bad x (List.mem_cons_of_mem _ m)) t

theorem at_edit (s : State) (xs : List Edit) (e : Edit) (ys : List Edit) :
    let before := (run s xs).2
    let a := repair before e
    (run s (xs ++ e :: ys)).1[xs.length]? = some a ∧
    Step before e a (fresh e) ∧
    (run s (xs ++ e :: ys)).2 = (run (advance before a) ys).2 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,correct s e,rfl⟩
  | cons x xs ih =>
    simp only [List.cons_append,run,List.length_cons,List.getElem?_cons_succ]
    exact ih _

end LinkGuard
