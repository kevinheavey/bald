import WasmStackRoom

/-! A stack of 64 KiB at the start of memory. Data ends at 70000, where the heap begins. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_memory_layout
namespace WasmStackExample

/-- Nothing refers to the heap. -/
def unasked : core.ops.function.FnOnce Unit Unit Bool where call_once _ _ := ok false

theorem placed : Stack.place 70000#u64 65536#u64 true false = ok (.Ok ⟨0#u64, 65536#u64⟩) := by
  have even : core.num.U64.is_multiple_of 65536#u64 16#u64 = ok true := congrArg ok (by decide +kernel)
  have sum : U64.checked_add 0#u64 65536#u64 = some 65536#u64 := by decide +kernel
  simp [Stack.place, even, sum, lift, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
theorem heap : Stack.heap_base unasked ⟨0#u64, 65536#u64⟩ 70000#u64 false () 4294967296#u64 = ok (.Ok 70000#u64) := by
  have most : core.cmp.impls.OrdU64.max 65536#u64 70000#u64 = 70000#u64 := by decide +kernel
  simp [Stack.heap_base, unasked, most, lift]

theorem fits : 65536 ≤ 70000 ∧ ∃ t, some 65536 = some t ∧ 65536 ≤ t := by
  obtain ⟨_, _, top, stack⟩ := WasmPlace.stack_room placed heap (Nat.le_refl _) (s := {}) (im := {stackTop := some 65536}) (fun _ => rfl) (fun h => by cases h) rfl
  exact ⟨top 65536 (.head _), stack rfl⟩

#print axioms fits
end WasmStackExample
