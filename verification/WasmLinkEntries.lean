import WasmLinkMemory

/-! The table entries of functions, from the one segment that a linker makes for them. Segments of the inputs aren't active, so they fill no table. -/
namespace WasmLink.Meaning
open CoreLink Tables

variable {l : Link} {m : Module} {im : Image}

private theorem list_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by
  simp [toList_data]

private theorem list_single (x : UInt8) : (single x).toList = [x] := by
  rw [toList_data]; rfl

/-- What a global holds that a loader sets. -/
theorem value_base {g : Nat} {a : Address} (small : g < 2^32) (global : importedGlobal? m g = some a) :
    value? m (expression [.global g]) = some a := by
  have bytes : (expression [.global g]).toList = 0x23 :: (numberBytes g ++ [0x0b]) := by
    have : expression [.global g] = single 0x23 ++ putUnsigned g ++ single 0x0b := by
      simp [expression, constants]; rfl
    rw [this, list_append, list_append, list_single, list_single, toList_data]
    simp [numberBytes]
  have none_ : constant? (expression [.global g]) = none := by unfold constant?; rw [bytes]; rfl
  have code : instructions? (expression [.global g]).toList = some [.globalGet g] := by
    rw [bytes]
    exact (WritesAll.one (.globalGet small)).go (by simp)
  simp only [value?, none_, code]
  simp [runOps, global]

theorem value_constant {e : Expr} {a : Nat} (h : constant? e = some a) : value? m e = some ⟨.fixed, a⟩ := by
  simp [value?, h]

theorem names_function {n : Nat} (small : n < 2^32) : funcRef? (functionRef n) = some n := by
  have bytes : (functionRef n).toList = 0xd2 :: (numberBytes n ++ [0x0b]) := by
    have : functionRef n = single 0xd2 ++ putUnsigned n ++ single 0x0b := by
      simp [functionRef, expression, constants]; rfl
    rw [this, list_append, list_append, list_single, list_single, toList_data]
    simp [numberBytes]
  unfold funcRef?
  rw [bytes]
  simp only [uleb_index small]

/-- A segment that code copies from, or that only declares functions. -/
def Idle (e : Element) : Prop := ∀ t o, e.placement ≠ .active t o

private theorem none_first {α β : Type} (g : α → Option β) (xs : List α) (h : ∀ x ∈ xs, g x = none) : xs.reverse.findSome? g = none :=
  List.findSome?_eq_none_iff.mpr fun x m => h x (by simpa using m)

/-- **Entry `p+k` has function `k` of the segment that starts at `p`.** -/
theorem entry_at {before after : List Element} {t p k f : Nat} {b : Base} {o : Expr} {type : ValType} {fs : List Nat}
    (elements : m.elements.toList = before ++ ⟨.active t o, type, (fs.map functionRef).toArray⟩ :: after) (idle : ∀ e ∈ before ++ after, Idle e)
    (start : value? m o = some ⟨b, p⟩) (at_ : fs[k]? = some f) (small : f < 2^32) : entryAt m t (p+k) = some f := by
  unfold entryAt
  rw [elements]
  simp only [List.reverse_append, List.reverse_cons, List.findSome?_append]
  rw [none_first _ after]
  rotate_left
  · intro e mem
    have := idle e (List.mem_append_right _ mem)
    split
    · next t' o' is => exact absurd is (this t' o')
    · rfl
  have there : k < fs.length := (List.getElem?_eq_some_iff.mp at_).1
  simp [origin?, start, at_, names_function small]

theorem based_elements {before after : List Element} {t p : Nat} {o : Expr} {type : ValType} {items : Array Expr}
    (elements : m.elements.toList = before ++ ⟨.active t o, type, items⟩ :: after) (idle : ∀ e ∈ before ++ after, Idle e)
    (start : value? m o = some ⟨if isMovable m then .table else .fixed, p⟩) :
    ∀ s ∈ m.elements, ∀ i e, s.placement = .active i e → (value? m e).map (·.base) = some (if isMovable m then .table else .fixed) := by
  intro s mem i e active
  have mem : s ∈ m.elements.toList := by simpa using mem
  rw [elements] at mem
  by_cases here : s ∈ before ++ after
  · exact absurd active (idle s here i e)
  · obtain rfl : s = ⟨.active t o, type, items⟩ := by
      simp only [List.mem_append, List.mem_cons] at mem here
      rcases mem with h | h | h
      · exact absurd (.inl h) here
      · exact h
      · exact absurd (.inr h) here
    cases active
    rw [start]; rfl

/-- Each segment has room in its table, or does nothing when the module starts. -/
theorem lands_elements {before after : List Element} {t p : Nat} {b : Base} {o : Expr} {type : ValType} {items : Array Expr}
    (elements : m.elements.toList = before ++ ⟨.active t o, type, items⟩ :: after) (idle : ∀ e ∈ before ++ after, Idle e)
    (start : value? m o = some ⟨b, p⟩) (room : p+items.size ≤ tableSize m t) :
    ∀ e ∈ m.elements, Idle e ∨ Lands m (tableSize m) e.items.size e.placement := by
  intro e mem
  have mem : e ∈ m.elements.toList := by simpa using mem
  rw [elements] at mem
  rcases List.mem_append.mp mem with h | h
  · exact .inl (idle e (List.mem_append_left _ h))
  rcases List.mem_cons.mp h with rfl | h
  · exact .inr ⟨t, o, p, rfl, by simp [origin?, start], room⟩
  · exact .inl (idle e (List.mem_append_right _ h))

theorem slot_placed {t : Thing} {n f : Nat} (place : 0 < n ∨ isMovable m = true) (has : im.at t = some f) (entry : entryAt m im.table n = some f) :
    l.Placed m im n (.slot t) := ⟨place, f, has, entry⟩

#print axioms value_base
#print axioms entry_at
#print axioms based_elements
#print axioms lands_elements
end WasmLink.Meaning
