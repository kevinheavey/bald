import WasmEdges
import WasmLinkLimited

/-! The stack and the data end where the heap may begin (`Limited`). -/
open Aeneas Aeneas.Std Result bald_wasm_memory_layout PartialLoop
namespace WasmPlace

/-- **There is room for the stack below the heap,** and for all data. `reserved` is where data ends, or the room that an incremental link leaves
behind it. The claim is about stacks whose top is an address: one that ends with the last byte of memory starts at 0, as an address wraps. -/
theorem stack_room {F : Type} {inst : core.ops.function.FnOnce F Unit Bool} {data_end size reserved limit heap : Std.U64} {first pic referenced : Bool} {defined : F} {k : Stack}
    (place : Stack.place data_end size first pic = ok (.Ok k)) (base : Stack.heap_base inst k reserved referenced defined limit = ok (.Ok heap))
    (room : data_end.val ≤ reserved.val) {s : WasmLink.Settings} {im : WasmLink.Meaning.Image} (top : s.options.movable = false → im.stackTop = some k.top.val)
    (none_ : s.options.movable = true → im.stackTop = none) (asked : s.options.stackSize = size.val) :
    data_end.val ≤ heap.val ∧ heap.val ≤ limit.val ∧ (∀ t ∈ im.stackTop.toList, t ≤ heap.val) ∧
      (s.options.movable = false → ∃ t, im.stackTop = some t ∧ s.options.stackSize ≤ t) := by
  obtain ⟨sum, _⟩ := stack_ok data_end size first pic _ place k rfl
  obtain ⟨above, behind, last⟩ := heap_ok inst k reserved referenced defined limit _ base heap rfl
  refine ⟨Nat.le_trans room behind, last, fun t mem => ?_, fun fixed => ⟨_, top fixed, by rw [asked, sum]; exact Nat.le_add_left _ _⟩⟩
  cases kind : s.options.movable with
  | true => rw [none_ kind] at mem; cases mem
  | false =>
    rw [top kind] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact above

#print axioms stack_room
end WasmPlace
