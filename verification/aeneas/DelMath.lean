import Straight

/-! Deleted byte ranges of a section, each a start and a length, in order and apart. How many bytes go before an offset. -/
namespace DelMath

abbrev Ranges := List (Nat × Nat)

/-- Each range ends before the next one starts. -/
def Apart (l : Ranges) : Prop := l.Pairwise fun a b => a.1 + a.2 ≤ b.1

def total (l : Ranges) : Nat := (l.map Prod.snd).sum

/-- The bytes of the ranges that end at or before `off`. -/
def removed (l : Ranges) (off : Nat) : Nat := total (l.filter fun r => r.1 + r.2 ≤ off)

/-- The deleted bytes before `off`, also inside a range. -/
def clipped (l : Ranges) (off : Nat) : Nat := (l.map fun r => min (off - r.1) r.2).sum

/-- Elements that satisfy a test come before the others, so counting them finds the boundary. -/
theorem boundary {α : Type} (p : α → Bool) (l : List α) (h : l.Pairwise fun a b => p b = true → p a = true) :
    (∀ i (x : i < l.length), p l[i] = decide (i < l.countP p)) ∧ l.filter p = l.take (l.countP p) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    obtain ⟨one,two⟩ := ih tail
    cases c : p a with
    | true =>
      refine ⟨fun i x => ?_,by simp [c,two]⟩
      cases i with
      | zero => simp [c]
      | succ i => simp only [List.getElem_cons_succ,one i (by simpa using x),List.countP_cons,c,ite_true]; congr 1; simp
    | false =>
      have none_ : ∀ b ∈ l, ¬ p b = true := fun b m e => by have := head b m e; simp [c] at this
      have zero : l.countP p = 0 := List.countP_eq_zero.mpr none_
      refine ⟨fun i x => ?_,by simp only [List.filter_cons,List.countP_cons,c,zero]; simpa using none_⟩
      cases i with
      | zero => simp [c,zero]
      | succ i => simp only [List.getElem_cons_succ,one i (by simpa using x),List.countP_cons,c,zero]; simp

/-- The number of ranges that end at or before `off`. -/
def finished (l : Ranges) (off : Nat) : Nat := l.countP fun r => r.1 + r.2 ≤ off
/-- The number of ranges that start at or before `off`. -/
def begun (l : Ranges) (off : Nat) : Nat := l.countP fun r => r.1 ≤ off

theorem step (l : Ranges) (k : Nat) (x : k < l.length) : total (l.take (k + 1)) = total (l.take k) + l[k].2 := by
  rw [List.take_add_one,List.getElem?_eq_getElem x,total,List.map_append,List.sum_append]; simp [total]

variable {l : Ranges} (apart : Apart l)
include apart

theorem finished_iff (off i : Nat) (x : i < l.length) : l[i].1 + l[i].2 ≤ off ↔ i < finished l off := by
  have := (boundary (fun r : Nat × Nat => decide (r.1 + r.2 ≤ off)) l
    (apart.imp fun {a b} h e => by simp only [decide_eq_true_iff] at e ⊢; omega)).1 i x
  exact decide_eq_decide.mp this

theorem begun_iff (off i : Nat) (x : i < l.length) : l[i].1 ≤ off ↔ i < begun l off := by
  have := (boundary (fun r : Nat × Nat => decide (r.1 ≤ off)) l
    (apart.imp fun {a b} h e => by simp only [decide_eq_true_iff] at e ⊢; omega)).1 i x
  exact decide_eq_decide.mp this

theorem removed_eq (off : Nat) : removed l off = total (l.take (finished l off)) := by
  have := (boundary (fun r : Nat × Nat => decide (r.1 + r.2 ≤ off)) l
    (apart.imp fun {a b} h e => by simp only [decide_eq_true_iff] at e ⊢; omega)).2
  exact congrArg total this

theorem order (i j : Nat) (y : j < l.length) (lt : i < j) : l[i].1 + l[i].2 ≤ l[j].1 := List.pairwise_iff_getElem.mp apart i j (by omega) y lt

/-- Ranges that lie apart are no longer together than where the last of them ends. -/
theorem fits (k : Nat) (x : k < l.length) : total (l.take k) ≤ l[k].1 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [step l k (by omega)]
    have := ih (by omega)
    have := order apart k (k + 1) x (by omega)
    omega

theorem below (off k : Nat) (le : k ≤ finished l off) : total (l.take k) ≤ off := by
  cases k with
  | zero => simp [total]
  | succ k =>
    have len : finished l off ≤ l.length := List.countP_le_length
    rw [step l k (by omega)]
    have := fits apart k (by omega)
    have := (finished_iff apart off k (by omega)).mpr (by omega)
    omega

theorem clipped_eq (off : Nat) : (begun l off = 0 ∧ clipped l off = 0) ∨
    ∃ k, ∃ x : k < l.length, begun l off = k + 1 ∧ clipped l off = total (l.take k) + min (off - l[k].1) l[k].2 := by
  have len : begun l off ≤ l.length := List.countP_le_length
  have whole : l = l.take (begun l off) ++ l.drop (begun l off) := (List.take_append_drop _ _).symm
  have rest : ((l.drop (begun l off)).map fun r => min (off - r.1) r.2).sum = 0 := by
    apply List.sum_eq_zero
    intro v m
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,x,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_drop]
    have x' : begun l off + i < l.length := by simpa [Nat.lt_sub_iff_add_lt,Nat.add_comm] using x
    have := mt (begun_iff apart off _ x').mp (by omega)
    omega
  have all : clipped l off = ((l.take (begun l off)).map fun r => min (off - r.1) r.2).sum := by
    conv_lhs => rw [clipped,whole,List.map_append,List.sum_append,rest]
    rfl
  cases c : begun l off with
  | zero => exact .inl ⟨rfl,by rw [all,c]; rfl⟩
  | succ k =>
    refine .inr ⟨k,by omega,rfl,?_⟩
    rw [all,c,List.take_add_one,List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,total]
    congr 2
    apply List.map_congr_left
    intro r m
    obtain ⟨i,x,rfl⟩ := List.mem_iff_getElem.mp m
    rw [List.getElem_take]
    have x' : i < k := by simp at x; omega
    have := order apart i k (by omega) x'
    have := (begun_iff apart off k (by omega)).mpr (by omega)
    omega

/-- One byte further, at most one more byte is deleted. -/
theorem clipped_succ (off : Nat) : clipped l (off + 1) ≤ clipped l off + 1 := by
  induction l with
  | nil => simp [clipped]
  | cons a l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
    have ih := ih tail
    simp only [clipped,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : a.1 ≤ off ∧ off < a.1 + a.2
    · have zero : (l.map fun r => min (off + 1 - r.1) r.2).sum = 0 := by
        apply List.sum_eq_zero
        intro v m
        obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
        have := head r mem
        omega
      omega
    · omega

/-- The bytes kept before an offset never decrease. -/
theorem kept_mono {a b : Nat} (le : a ≤ b) : a + clipped l b ≤ b + clipped l a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := clipped_succ apart (a + n); have := ih (by omega); rw [← Nat.add_assoc]; omega

end DelMath
