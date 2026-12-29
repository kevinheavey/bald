import WasmLinkStages

/-! Memory that fits its contents and the options meets `Limited`. `Sized` is what a linker has to get right when it chooses the
limits, in terms of the bytes that have a fixed place. -/
namespace WasmLink.Meaning
open CoreLink

/-- Limits of a memory whose first `used` bytes have a fixed place. -/
structure Sized (s : Settings) (used : Nat) (m : Limits) : Prop where
  wide : m.wide = s.options.wide
  page : m.page = none
  /-- There is room for the initial heap after them. -/
  least : used+s.initialHeap ≤ m.min*pageSize
  initial : ∀ n, s.initialMemory = some n → m.min*pageSize = n
  limit : m.max = match s.maxMemory with
    | some n => some (n/pageSize)
    | none => s.usualLimit m.min

variable {s : Settings} {used : Nat} {m : Module} {mem : Limits}

theorem Sized.least_eq (h : Sized s used mem) (only : memory? m = some mem) : leastMemory m = mem.min*pageSize := by
  simp [Meaning.leastMemory, only, h.page, pageSize]

/-- **Limits,** for what concerns the memory alone. `tops` are the addresses that the heap has to follow. -/
theorem Sized.limited (h : Sized s used mem) (only : memory? m = some mem) :
    (memory? m).map (·.wide) = some s.options.wide ∧
    (∀ n, s.initialMemory = some n → leastMemory m = n) ∧
    (∀ t ≤ used, t+s.initialHeap ≤ leastMemory m) ∧
    (memory? m).map (·.max) = some (match s.maxMemory with
      | some n => some (n/pageSize)
      | none => s.usualLimit (leastMemory m/pageSize)) := by
  have least := h.least_eq only
  refine ⟨by simp [only, h.wide], fun n hn => least.trans (h.initial n hn), fun t ht => ?_, ?_⟩
  · have := h.least
    omega
  · rw [least, Nat.mul_div_cancel _ (by decide), only, Option.map_some, h.limit]

/-- Without a loader, all of the memory that the module asks for is there. -/
theorem memorySize_fixed (fixed : isMovable m = false) : memorySize m = leastMemory m := by
  cases h : memory? m <;> simp [memorySize, leastMemory, h, fixed]

end WasmLink.Meaning
