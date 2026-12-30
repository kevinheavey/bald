import WasmMemoryTypes
import PartialLoop

/-! The address that each of the linker's own names stands for. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_types PartialLoop
namespace WasmNamedEdges
set_option linter.unusedTactic false

open bald_wasm_options in
theorem edges_ok (e : Edges) (bits : Nat) (limit : e.address_limit.val = 2^bits-1) (heap : e.heap_base.val ≤ e.address_limit.val)
    (data : e.data_end.val ≤ e.address_limit.val) (n : LinkerSymbol) :
    Gives (Edges.of e n) fun r => ∀ a, r = some a → match n with
      | .HeapBase => a = e.heap_base
      | .DataEnd => a = e.data_end
      | .GlobalBase | .DsoHandle => a = e.data_start
      | .StackLow => a = e.stack_bottom
      | .StackHigh => a = e.stack_top
      | .FirstPageEnd => a = e.first_page_end
      | .HeapEnd => a.val = e.heap_end.val%2^bits
      | .RodataStart | .RodataEnd => False := by
  have low : ∀ x : Std.U64, x.val ≤ e.address_limit.val → x &&& e.address_limit = x := by
    intro x h
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, limit, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos bits; omega)
  unfold Edges.of
  cases n
  case HeapBase => exact Gives.step fun i c => Gives.ret fun a eq => by cases eq; rw [← (by simpa [lift] using c : _ = i)]; exact low _ heap
  case DataEnd => exact Gives.step fun i c => Gives.ret fun a eq => by cases eq; rw [← (by simpa [lift] using c : _ = i)]; exact low _ data
  case HeapEnd =>
    refine Gives.step fun i c => Gives.ret fun a eq => ?_
    cases eq
    rw [← (by simpa [lift] using c : _ = i), UScalar.val_and, limit, Nat.and_two_pow_sub_one_eq_mod]
  all_goals exact Gives.ret fun a eq => by cases eq; try rfl

#print axioms edges_ok
end WasmNamedEdges
