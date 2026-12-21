import OperandHistory
import OperandMessages

/-! Resolution is total. No invalid field is silently accepted and
every rejection has a nonempty ordered set of messages. -/
open Aeneas Aeneas.Std Result limits limits.args
namespace Wasm.Operands

theorem choose (w : Words) (fixed : Bool) :
    (messages w fixed = [] ∧ ∃ page max,
      format w = some page ∧ cap w fixed = some max ∧
      Requests.resolve (requests w fixed) = ok (.Ok (config w page max))) ∨
    (messages w fixed ≠ [] ∧
      Requests.resolve (requests w fixed) = ok (.Err (errors w fixed))) := by
  rw [resolve]
  unfold decision
  cases fails : failed (flags w) <;> cases page : format w <;> cases max : cap w fixed <;>
    simp [clean, fails, page, max]

def execute (xs : List Edit) : Result Requests := do
  let initial ← fresh
  run xs initial

theorem inputs (xs : List Edit) :
    ∃ w : Words, execute xs = ok (requests w (locked xs)) ∧
      ∀ k, w.read k = last xs k := by
  obtain ⟨u, step, atSlot⟩ := history xs empty false
  refine ⟨u, ?_, ?_⟩
  · simpa [execute, fresh_eq] using step
  · intro k
    have zero : empty.read k = none := by cases k <;> rfl
    rw [atSlot, zero]
    cases last xs k <;> rfl

#print axioms choose
#print axioms inputs

end Wasm.Operands
