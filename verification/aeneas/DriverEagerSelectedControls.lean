import DriverEagerSelectedCaller

open Aeneas Aeneas.Std Result bald_resolve_extract_types
namespace LinkReference.Equivalence.DriverEagerSelected.Controls

local instance : Foreign Unit := by constructor <;> exact Nat
local instance : Calls Unit := by constructor <;> intros <;> exact fail .undef

private abbrev token (n : Nat) : Obj := n
private def empty (α : Type) : Slice α := .from [] (by simp)
private def labels : Labels Unit := ⟨id, fun _ => (token 4), fun _ => (token 5), fun _ => (token 6)⟩
private def roots : Roots :=
  ⟨empty _, none, .from [(7 : Nat),(8 : Nat)] (by scalar_tac), empty _, .from [(7 : Nat)] (by scalar_tac),
    empty _, ⟨empty _, none, none, false, 0#usize, 0#usize, empty _, empty _⟩,
    false, true, false, false, false⟩

-- Even with record_load_order set, extraction-only names stay out of
-- forced, and a repeated native-name object occupies two live positions.
theorem repeated :
    let a := args labels roots (token 1) (token 2) [token 9, token 9]
    a.roots.undefined = [(7 : Nat),(8 : Nat)] ∧ a.roots.forced = [(7 : Nat)] ∧
    a.roots.recordLoadOrder = true ∧
    ∃ s, consumeRoute roots
      (route labels roots [(8 : Nat)] (fun _ => 0x80000000)
        (token 1) (token 2) (token 3) (token 4) [token 9, token 9]) = some (.ok s, none) ∧
      s.live.val = [true,true] ∧ project s = { live := [true,true] } ∧
      s.script_definitions.val = [] := by
  refine ⟨?_, ?_, rfl, two labels roots [(8 : Nat)] (fun _ => 0x80000000)
    (token 1) (token 2) (token 3) (token 4) (token 9) (token 9)
    rfl ?_ rfl (.inr rfl) (.inr rfl)⟩
  all_goals simp [args, rootsView, roots, labels]

theorem reject_mixed :
    [DriverOnepassRoute.LoadedFile.eager (token 9), .member (token 3) 1 1, .eager (token 9)].mapM decode = none ∧
    [DriverOnepassRoute.LoadedFile.eager (token 9), .dso (token 4)].mapM decode = none := by
  exact ⟨rfl,rfl⟩

theorem reject_operands :
    let a := args labels roots (token 1) (token 2) [token 9, token 9]
    engine roots { a with why := some (token 3) } = .error () ∧
    engine roots { a with catalog := some (token 2) } = .error () ∧
    engine roots { a with roots := { a.roots with expressions := some (token 4) } } = .error () ∧
    engine roots { a with files := [.eager (token 9), .member (token 3) 1 1] } = .error () := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- Two different files may give the same all-true mask. They still cannot
-- be transposed in the arguments of the reached call.
theorem reject_swap (a b : Obj) (distinct : a ≠ b) :
    (args labels roots (token 1) (token 2) [a,b]).files ≠
    (args labels roots (token 1) (token 2) [b,a]).files := by
  intro swapped
  exact distinct (by simpa [args] using congrArg List.head? swapped)

theorem reject_stale :
    ∀ s : Selection, s.live.val = [true,true] →
      DriverOnepassRoute.consume (fun x : Selection => x.live.val) (some [true,false])
        (.ok s : Except Unit Selection) = none := by
  intro s h
  simp [DriverOnepassRoute.consume, DriverOnepassRoute.checkPlan, h]

#print axioms repeated
#print axioms reject_mixed
#print axioms reject_operands
#print axioms reject_swap
#print axioms reject_stale
end LinkReference.Equivalence.DriverEagerSelected.Controls
