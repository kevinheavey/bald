import DriverThreads

/-! Every interleaving has a replay, even if writers race on the same byte. -/
namespace DriverThreads
open LinkRoutes

private theorem exhausted {ws : List Stores} (h : Mixed ws []) : ws.flatten = [] := by
  generalize e : ([] : Stores) = all at h
  induction h with
  | nil => rfl
  | cons tail step ih =>
    cases e
    cases step
    exact ih rfl

private theorem first {ws : List Stores} {x : Nat × UInt8} {xs : Stores}
    (h : Mixed ws (x :: xs)) :
    ∃ i, (pull 1 i ws).1 = [x] ∧ Mixed (pull 1 i ws).2 xs := by
  generalize e : x :: xs = all at h
  induction h generalizing xs with
  | nil => cases e
  | cons tail step ih =>
    cases e
    cases step with
    | left rest => exact ⟨0, rfl, .cons tail rest⟩
    | right rest =>
      obtain ⟨i, head, more⟩ := ih rfl
      exact ⟨i+1, head, .cons more rest⟩

/-- One dispatch per store, leaving nothing for the serial drain. -/
theorem replay {ws : List Stores} {all : Stores} (h : Mixed ws all) :
    ∃ ids : List Nat, ids.length = all.length ∧ trace (ids.map (·, 1)) ws = all := by
  induction all generalizing ws with
  | nil => exact ⟨[], rfl, exhausted h⟩
  | cons x xs ih =>
    obtain ⟨i, head, more⟩ := first h
    obtain ⟨ids, size, eq⟩ := ih more
    exact ⟨i :: ids, by simp [size], by simp [trace, head, eq]⟩

theorem threads_iff (mix : Nat → List Stores → ByteArray) :
    Threads mix ↔ ∀ n ws, ∃ plan, mix n ws = chunks plan n ws := by
  constructor
  · intro h n ws
    obtain ⟨all, valid, eq⟩ := h n ws
    obtain ⟨ids, _, same⟩ := replay valid
    exact ⟨ids.map (·, 1), by rw [eq, chunks, run_eq, same]⟩
  · intro h n ws
    obtain ⟨plan, eq⟩ := h n ws
    exact ⟨_, trace_mixed plan ws, eq.trans (run_eq plan ws _)⟩

end DriverThreads
