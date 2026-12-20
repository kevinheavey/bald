import CliArgs

/-! Observations on successful invocations. No bound on the number of
scopes, operands or toggles before or after a particular library. -/
namespace CliArgs
open CliMode

def names (es : List Event) := es.filterMap fun
  | .lib n => some n
  | _ => none

theorem recorded {s t : State} {es : List Event} (ok : eval s es = .ok t) :
    ∃ extra, t.libs.reverse = s.libs.reverse ++ extra ∧ extra.map Prod.fst = names es := by
  induction es generalizing s with
  | nil => cases ok; exact ⟨[], by simp, rfl⟩
  | cons e es ih =>
    obtain ⟨u, one, rest⟩ := split_eval (xs := [e]) (ys := es) ok
    obtain ⟨more, entries, keys⟩ := ih rest
    change apply s e >>= (fun v => Except.ok v) = Except.ok u at one
    cases e with
    | lib n =>
      cases one
      exact ⟨(n, s.localFlags) :: more, by simpa using entries, by simp [keys, names]⟩
    | _ =>
      refine ⟨more, ?_, by simpa [names] using keys⟩
      simp only [apply] at one
      try split at one
      all_goals cases one <;> exact entries

/-- The library at any chosen occurrence has the settings from its prefix.
Later changes and pops cannot remove or replace it. -/
theorem capture {s t : State} {before after : List Event} {n : String}
    (ok : eval s (before ++ .lib n :: after) = .ok t) :
    ∃ u more, eval s before = .ok u ∧
      t.libs.reverse = u.libs.reverse ++ (n, u.localFlags) :: more ∧
      more.map Prod.fst = names after := by
  obtain ⟨u, first, rest⟩ := split_eval ok
  obtain ⟨more, entries, keys⟩ := recorded
    (s := {u with libs := (n, u.localFlags) :: u.libs}) (es := after) rest
  exact ⟨u, more, first, by simpa using entries, keys⟩

/-- The output requests alone determine mode state. All library operands
survive in their original order, including duplicates. -/
theorem decisions (lld : Bool) (es : List Event) {t : State}
    (ok : eval {mode := initial lld} es = .ok t) :
    firstConflict lld [] (requests es) = none ∧
    t.mode = describe lld (requests es).reverse ∧
    ∀ k, (effective k t).map Prod.fst = names es := by
  have h := project ok
  rw [from_requests] at h
  cases e : firstConflict lld [] (requests es) <;> rw [e] at h
  · obtain ⟨extra, entries, keys⟩ := recorded ok
    simp only [Except.ok.injEq] at h
    refine ⟨rfl, h.symm, fun k => ?_⟩
    rw [effective_order, entries]
    exact keys
  · contradiction

def policies (es : List Event) := es.filterMap fun
  | .policy f => some f
  | _ => none

theorem same_driver {s t : Summary} {k : Kind} (ok : step s k = .ok t) :
    isLld t = isLld s := by
  cases s <;> simp [step] at ok
  · split at ok <;> cases ok <;> rfl
  · cases ok; rfl

/-- Scopes and mode changes never reset the global diagnostic policy. -/
theorem policy_history {s t : State} {es : List Event} (ok : eval s es = .ok t) :
    t.policy = (policies es).foldl (CliPolicy.step (isLld s.mode)) s.policy := by
  induction es generalizing s with
  | nil => cases ok; rfl
  | cons e es ih =>
    obtain ⟨u, one, rest⟩ := split_eval (xs := [e]) (ys := es) ok
    rw [ih rest]
    change apply s e >>= (fun v => Except.ok v) = Except.ok u at one
    cases e with
    | mode k =>
      simp only [apply] at one
      split at one
      · contradiction
      · rename_i m eq
        cases one
        simp [policies, same_driver eq]
    | _ =>
      simp only [apply] at one
      try split at one
      all_goals cases one <;> rfl

end CliArgs
