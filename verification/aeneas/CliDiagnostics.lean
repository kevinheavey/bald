import CliDeferredRefines

/-! Mixed histories of words already accepted by a handler. A clear or
failure is attributed using the actual spelling and grammar. A failure
with no slot takes precedence immediately, even over earlier pending
errors. No assumption that all words have a slot is needed. -/

open Aeneas Aeneas.Std Result alloc.vec bald_args_parser bald_args_parser.bald_args_last_wins
open CliDeferred

namespace CliDeferred.Extracted

def collect {E : Type} : List (Event E) → List (CliDeferred.Occurrence Owner E) × Option E
  | [] => ([], none)
  | (w, e) :: rest =>
    match destination w with
    | none =>
      match e with
      | some err => ([], some err)
      | none => collect rest
    | some k =>
      let (ks, answer) := collect rest
      ((.Last k, e) :: ks, answer)

def reply {E : Type} : Option E → core.result.Result Unit E
  | none => .Ok ()
  | some e => .Err e

variable {σ : Type} [Payload σ]

theorem mixed (q : Deferred) (os : List (Event anyhow.Error))
    (room : q.val.length + os.length ≤ Std.Usize.max) :
    ∃ r, run q os = ok (reply (collect os).2, r) ∧
      r.val = (collect os).1.foldl update q.val := by
  induction os generalizing q with
  | nil => exact ⟨q, rfl, rfl⟩
  | cons event rest ih =>
    rcases event with ⟨w, e⟩
    simp only [List.length_cons] at room
    cases known : destination w with
    | none =>
      cases e with
      | none =>
        have noop : q.begin w.arg w.grammar = ok (w,q) := by
          simp [Deferred.begin, slot_eq, known, Vec.is_empty]
        obtain ⟨r, call, h⟩ := ih q (by omega)
        exact ⟨r, by simp [run, visit, noop, call, collect, known], by simp [collect, known, h]⟩
      | some err =>
        obtain ⟨start, reject⟩ := unregistered q w err known
        exact ⟨q, by simp [run, visit, start, reject, collect, known, reply], by simp [collect, known]⟩
    | some k =>
      obtain ⟨r, call, hr⟩ := visit_eq q (w,e) k known (by omega)
      have len : (record (Owner.Last k, e)).length ≤ 1 := by cases e <;> simp [record]
      have fit : r.val.length + rest.length ≤ Std.Usize.max := by
        simp only [hr, update, List.length_append, replace]
        have kept := List.length_filter_le (fun x : Owner × anyhow.Error => x.1 != Owner.Last k) q.val
        omega
      obtain ⟨v, tail, hv⟩ := ih r fit
      exact ⟨v, by simp [run, call, tail, collect, known], by simp [collect, known, hv, hr]⟩

def check (os : List (Event anyhow.Error)) : Result (core.result.Result Unit anyhow.Error × Deferred) := do
  let (answer, pending) ← run (Vec.new _) os
  match answer with
  | .Ok () => Deferred.finish pending
  | .Err e => ok (.Err e, pending)

def expected (os : List (Event anyhow.Error)) : core.result.Result Unit anyhow.Error :=
  match (collect os).2 with
  | some err => .Err err
  | none => status (survivors (collect os).1)

theorem diagnostics (os : List (Event anyhow.Error)) (room : os.length ≤ Std.Usize.max) :
    ∃ r, check os = ok (expected os, r) := by
  obtain ⟨q, call, h⟩ := mixed (Vec.new _) os (by simpa using room)
  simp [CliDeferred.history, untouched] at h
  cases stop : (collect os).2 with
  | some e => exact ⟨q, by simp [check, call, stop, reply, expected]⟩
  | none =>
    obtain ⟨r, done, _⟩ := finish q
    rw [h] at done
    exact ⟨r, by simp [check, call, stop, reply, expected, done]⟩

end CliDeferred.Extracted
