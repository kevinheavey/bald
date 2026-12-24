import ShortDynamic

/-! First facts for the proof that the detailed description implies the short one for programs with a loader. References that the loader resolves don't
change the sections of the objects (`bound_section`), and a file that only moves is loaded as a static program that relocates itself
(`moves_memory`). -/
namespace Short

variable {cleared : List (Nat × Nat × Nat)} {ask : Name → Option (Name × Option Version)} {answer : Bool → Name → Option Version → Option (Nat × Nat × Nat)} {x : Inputs}

theorem bound_size : (bound cleared ask answer x).size = x.size := by simp [bound]

theorem bound_object {o : Nat} (lt : o < x.size) : (bound cleared ask answer x)[o]!.sections = x[o]!.sections ∧
    (bound cleared ask answer x)[o]!.groups = x[o]!.groups ∧ (bound cleared ask answer x)[o]!.bytes = x[o]!.bytes ∧ (bound cleared ask answer x)[o]!.member = x[o]!.member := by
  have lt' : o < (bound cleared ask answer x).size := by rw [bound_size]; exact lt
  rw [getElem!_pos _ o lt',getElem!_pos _ o lt]
  simp [bound]

/-- The sections of the objects stay the same. -/
theorem bound_section (q : Nat × Nat) : (bound cleared ask answer x).at_ q = x.at_ q := by
  unfold Inputs.at_
  by_cases lt : q.1 < x.size
  · rw [(bound_object lt).1]
  · rw [getElem!_neg (bound cleared ask answer x) q.1 (by rw [bound_size]; exact lt),getElem!_neg x q.1 lt]

theorem bound_groups (o : Nat) : (bound cleared ask answer x)[o]!.groups = x[o]!.groups := by
  by_cases lt : o < x.size
  · exact (bound_object lt).2.1
  · rw [getElem!_neg (bound cleared ask answer x) o (by rw [bound_size]; exact lt),getElem!_neg x o lt]

/-- So do the copies of COMDAT groups that are left out. -/
theorem bound_dropped (o s : Nat) : dropped (bound cleared ask answer x) o s = dropped x o s := by
  unfold dropped
  simp only [bound_groups]

theorem find_same {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons,List.find?_cons,h a (List.mem_cons_self ..),find_same fun b mem => h b (List.mem_cons_of_mem _ mem)]

/-- Byte `i` of a number. -/
theorem byte_wraps (v i : Nat) (lt : i < 8) : v % 2^64 / 256^i % 256 = v / 256^i % 256 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- A file in which the loader only moves words and calls resolvers has the memory of a static program that does this itself. -/
theorem moves_memory {m : Module} {find : Need → Name → Option Version → Option Definition}
    (only : ∀ e ∈ entries m.file, e.kind = 8 ∨ e.kind = 37 ∧ m.bias+e.addend < 2^64) (now : eager m.file = true) :
    m.memory find = (Image.moved m.file m.bias).memory := by
  funext a
  unfold Module.memory Image.moved
  dsimp only
  by_cases low : a < m.bias
  · rw [ite_eq_left_iff.mpr (fun h => absurd low h),ite_eq_right_iff.mpr (fun h => absurd low (Nat.not_lt.mpr h))]
  · have high : m.bias ≤ a := Nat.not_lt.mp low
    simp only [low,high,ite_true,ite_false,now,Bool.not_true,Bool.false_and,Bool.false_eq_true]
    have width : ∀ e ∈ entries m.file, e.width m.file = 8 := fun e mem => by
      unfold Fixup.width
      rcases only e mem with k | ⟨k,_⟩ <;> simp [k]
    have same : (entries m.file).find? (fun e => decide (e.site ≤ a-m.bias) && decide (a-m.bias < e.site+e.width m.file)) =
        (entries m.file).find? fun e => decide (e.site ≤ a-m.bias) && decide (a-m.bias < e.site+8) := by
      apply find_same
      intro e mem
      rw [width e mem]
    rw [same]
    cases found : (entries m.file).find? fun e => decide (e.site ≤ a-m.bias) && decide (a-m.bias < e.site+8) with
    | none => rfl
    | some e =>
      have mem := List.mem_of_find?_eq_some found
      have here := List.find?_some found
      simp only [Bool.and_eq_true,decide_eq_true_eq] at here
      rcases only e mem with k | ⟨k,small⟩
      · simp only [Module.filled,k,Option.map_some,Word.cell]
        simp only [show (8 : Nat) = 37 ↔ False by decide,ite_false]
        rw [byte_wraps _ _ (by omega)]
      · simp only [Module.filled,k,Option.map_some,Word.cell,ite_true,Nat.mod_eq_of_lt small]

end Short
