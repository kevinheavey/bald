import CliThreadError

/-! The last visible count decides the slot. Intervening failures preserve
the last successful state. A successful final count erases all earlier
diagnostics for that slot, without changing the order of other errors. -/
open Aeneas Aeneas.Std Result
open bald_args_parser bald_args_parser.bald_args_last_wins bald_args_threads
open CliDeferred.Extracted

namespace CliThreads

variable {σ : Type} [Payload σ]
variable (cap : Std.Usize) (format : Str → anyhow.Error)

def run (q : Deferred) (old : Selection) : List CountWord →
    Result (core.result.Result Unit anyhow.Error × Selection × Deferred)
  | [] => ok (.Ok (), old, q)
  | w :: ws => do
    let (status, s, r) ← write cap format q old w
    match status with
    | .Ok () => run r s ws
    | .Err e => ok (.Err e, s, r)

/-- The specification ignores rejected counts when choosing workers. -/
def workers (old : Selection) (ws : List CountWord) : Selection :=
  ws.foldl (fun prev w => (parse cap .ElfLld w.value).getD prev) old

def diagnostic (w : CountWord) : Option anyhow.Error :=
  if (parse cap .ElfLld w.value).isSome then none else some (format w.value)

private theorem replace (q : CliDeferred.Pending Owner anyhow.Error) (e f : Option anyhow.Error) :
    CliDeferred.update (CliDeferred.update q (.Last key, e)) (.Last key, f) =
      CliDeferred.update q (.Last key, f) := by
  cases e <;> simp [CliDeferred.update, CliDeferred.replace, CliDeferred.record, List.filter_filter]

theorem validate (old : Selection) (w : CountWord) :
    (changeCount cap old w).2 = (parse cap .ElfLld w.value).getD old ∧
    failure format (changeCount cap old w).1 = diagnostic cap format w := by
  cases h : parse cap .ElfLld w.value <;> simp [changeCount, setting, update, failure, diagnostic, h]

theorem history (q : Deferred) (old : Selection) (ws : List CountWord) (last : CountWord)
    (room : q.val.length + ws.length < Std.Usize.max) :
    ∃ r, run cap format q old (ws ++ [last]) =
        ok (.Ok (), workers cap old (ws ++ [last]), r) ∧
      r.val = CliDeferred.update q.val (.Last key, diagnostic cap format last) := by
  induction ws generalizing q old with
  | nil =>
    obtain ⟨r, call, hr⟩ := one cap format q old last (by simpa using room)
    obtain ⟨state, err⟩ := validate cap format old last
    exact ⟨r, by simp [run, call, state, workers], by rw [hr, err]⟩
  | cons w ws ih =>
    rw [List.length_cons] at room
    obtain ⟨r, call, hr⟩ := one cap format q old w (by omega)
    obtain ⟨state, err⟩ := validate cap format old w
    rw [err] at hr
    have fit : r.val.length + ws.length < Std.Usize.max := by
      rw [hr, CliDeferred.update, List.length_append, CliDeferred.replace]
      have kept := List.length_filter_le (fun x : Owner × anyhow.Error => x.1 != Owner.Last key) q.val
      cases diagnostic cap format w <;> simp only [CliDeferred.record, List.length_nil, List.length_cons] <;> omega
    obtain ⟨t, tail, ht⟩ := ih r (changeCount cap old w).2 fit
    refine ⟨t, ?_, by rw [ht, hr, replace]⟩
    rw [state] at tail
    simp [run, call, state, tail, workers]

/-- Once this slot is the only possible error, finishing reports the
last invalid count or delivers exactly the last valid selection. -/
theorem finish (old : Selection) (ws : List CountWord) (last : CountWord)
    (room : ws.length < Std.Usize.max) :
    (do
      let (answer, state, pending) ← run cap format (alloc.vec.Vec.new _) old (ws ++ [last])
      match answer with
      | .Err e => ok (.Err e : core.result.Result Selection anyhow.Error)
      | .Ok () =>
        let (result, _) ← Deferred.finish pending
        match result with
        | .Err e => ok (.Err e)
        | .Ok () => ok (.Ok state)) =
    ok (match parse cap .ElfLld last.value with
      | none => .Err (format last.value)
      | some state => .Ok state) := by
  obtain ⟨r, call, hr⟩ := history cap format (alloc.vec.Vec.new _) old ws last (by simpa using room)
  obtain ⟨t, done, _⟩ := CliDeferred.Extracted.finish r
  rw [hr] at done
  cases h : parse cap .ElfLld last.value <;>
    simp [call, done, CliDeferred.update, CliDeferred.replace, CliDeferred.record, diagnostic,
      h, status, workers, List.foldl_append]

end CliThreads
