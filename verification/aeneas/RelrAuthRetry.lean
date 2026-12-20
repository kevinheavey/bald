import DynAuthHints

/-! ELF8. Two consecutive calls to the production reservation rule.
After a decrease every later count, including a rebound, keeps RELA. -/
open Aeneas Aeneas.Std Result bald_aarch64_pauth_got
namespace Relr.Extracted
open Dynamic.Backend.Auth Dynamic.Backend.Auth.Extracted

abbrev Decisions := (Hints × Bool) × Hints × Bool

def Reservation (initial available required count later : Nat) (out : Decisions) : Prop :=
  let first := out.1.1
  let done := out.1.2
  let last := out.2.1
  let settled := out.2.2
  (done ↔ initial = count ∧ required ≤ available) ∧
  (first.fallback ↔ count < initial) ∧
  (if count < initial then first = ⟨0, 0, true⟩
   else first.bytes = max available required ∧ first.count = count) ∧
  (if count < initial ∨ later < count then
     last = ⟨0, 0, true⟩ ∧ (settled ↔ count < initial ∧ required = 0)
   else (settled ↔ later = count) ∧ last.bytes = first.bytes ∧
     last.count = later ∧ last.fallback = false)

theorem twoDecisions (initial available required count later : Nat) :
    let first := retry ⟨available, initial, false⟩ required count
    Reservation initial available required count later (first, retry first.1 required later) := by
  by_cases shrink : count < initial
  · simp [Reservation, retry, Mir.shrink, Mir.fits, shrink]
    omega
  · by_cases again : later < count <;>
      simp [Reservation, retry, Mir.shrink, Mir.fits, shrink, again] <;> omega

abbrev MakeSection (F : Type) := core.ops.function.FnOnce F Std.U64 bald_layout_merge_types.OutputSectionId

def passes {F : Type} (create : MakeSection F) (f : F) (s : State)
    (available required count later : Std.U64) : Result Decisions := do
  let pass ← s.next_hints available required count
  let next ← bald_aarch64_auth_relr.State.reserve create pass.1 f
  let last ← advance next pass.1.bytes required later
  ok ((hints pass.1, pass.2), last)

private theorem start (s : State) (a r p : Std.U64) :
    ∃ h b, s.next_hints a r p = ok (h, b) ∧
      (hints h, b) = retry ⟨a.val, s.packed.val, s.fallback⟩ r.val p.val := by
  have eq := Dynamic.Backend.Auth.Extracted.next s a r p
  unfold advance at eq
  cases run : s.next_hints a r p <;> rw [run] at eq <;> simp at eq
  rename_i x
  cases x
  exact ⟨_, _, rfl, by simpa using eq⟩

/-- The section allocator may choose any identifier. Its result cannot
influence the count, the next byte reservation or the settlement test. -/
theorem reservationRebound {F : Type} (create : MakeSection F) (f : F) (s : State)
    (available required count later : Std.U64) (fresh : s.fallback = false)
    (allocate : ∀ bytes, ∃ id, create.call_once f bytes = ok id) :
    passes create f s available required count later ⦃ out =>
      Reservation s.packed.val available.val required.val count.val later.val out ⦄ := by
  obtain ⟨first, done, actual, predicted⟩ := start s available required count
  rw [fresh] at predicted
  have result := twoDecisions s.packed.val available.val required.val count.val later.val
  dsimp only at result
  rw [← predicted] at result
  simp only [passes, actual, bind_ok, reserve]
  by_cases empty : first.bytes.val = 0
  · simp only [empty, ite_true, bind_ok, Dynamic.Backend.Auth.Extracted.next, WP.spec_ok]
    simpa only [hints, empty] using result
  · obtain ⟨id, success⟩ := allocate first.bytes
    simp only [empty, ite_false, success, bind_ok, Dynamic.Backend.Auth.Extracted.next, WP.spec_ok]
    exact result

#print axioms reservationRebound
end Relr.Extracted
