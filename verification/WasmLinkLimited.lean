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

/-- What has a fixed place is in memory. That goes for the start of the heap. -/
theorem Sized.inside (h : Sized s used mem) (only : memory? m = some mem) (fixed : isMovable m = false) : used ≤ memorySize m := by
  rw [memorySize_fixed fixed, h.least_eq only]
  exact Nat.le_trans (Nat.le_add_right _ _) h.least

/-- What layout and the writers of imports, data, elements and `dylink.0` have to show besides. `used` is where the heap may begin. -/
structure Below (s : Settings) (l : Link) (used : Nat) (im : Image) (m : Module) : Prop where
  movable : isMovable m = s.options.movable
  /-- What a loader reserves. -/
  loaded : isMovable m = true → memorySize m ≤ used
  data : ∀ d ∈ m.data, d.placement = .passive ∨ Lands m (fun _ => if isMovable m then memorySize m else used) d.bytes.size d.placement
  elements : ∀ e ∈ m.elements, Idle e ∨ Lands m (tableSize m) e.items.size e.placement
  top : ∀ t ∈ im.stackTop.toList, t ≤ used
  stack : s.options.movable = false → ∃ t, im.stackTop = some t ∧ s.options.stackSize ≤ t
  imported : ∀ p, s.importMemory = some p → ∃ i ∈ m.imports, isMemory i.item = true ∧ (i.module, i.name) = p
  described : l.loads = true → l.Described s m

/-- **Limits.** Memory of the right size has the stage, if everything with a fixed place is below the heap. -/
theorem Sized.all {l : Link} {im : Image} (h : Sized s used mem) (only : memory? m = some mem) (same : l.options = s.options)
    (below : Below s l used im m) : Limited s l im m := by
  obtain ⟨wide, initial, heap, limit⟩ := h.limited only
  have room : used ≤ leastMemory m := by have := heap used (Nat.le_refl _); omega
  have size : memorySize m ≤ leastMemory m := by
    cases kind : isMovable m with
    | true => exact Nat.le_trans (below.loaded kind) room
    | false => exact Nat.le_of_eq (memorySize_fixed kind)
  refine ⟨same ▸ wide, same ▸ below.movable, fun d hd => ?_, below.elements, initial, fun n hn t ht => hn ▸ heap t (below.top t ht), fun fixed => ?_, size, limit, below.imported,
    below.described⟩
  · refine (below.data d hd).imp_right fun ⟨i, e, a, is, at_, fits⟩ => ⟨i, e, a, is, at_, ?_⟩
    cases kind : isMovable m with
    | true => simpa [kind] using fits
    | false =>
      rw [memorySize_fixed kind]
      simp only [kind] at fits
      exact Nat.le_trans fits room
  · obtain ⟨t, is, enough⟩ := below.stack fixed
    exact ⟨by simp [is], Nat.le_trans enough (Nat.le_trans (below.top t (by simp [is])) room)⟩

#print axioms Sized.all
end WasmLink.Meaning
