import RustText
import LoopRounds
import ParseRun

/-! Loops that look for a byte: forwards from an index, or backwards from an end. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace SliceScan

/-- What a list has from `a` on, before `b`. -/
def part {α : Type} (l : List α) (a b : Nat) : List α := (l.drop a).take (b-a)

theorem part_full {α : Type} (l : List α) (a : Nat) : part l a l.length = l.drop a :=
  List.take_of_length_le (by simp)

theorem part_self {α : Type} (l : List α) (a : Nat) : part l a a = [] := by simp [part]

theorem part_cons {α : Type} {l : List α} {a b : Nat} (h : a < b) (le : b ≤ l.length) : part l a b = l[a] :: part l (a+1) b := by
  rw [part,List.drop_eq_getElem_cons (by omega),show b-a = (b-(a+1))+1 by omega,List.take_succ_cons]; rfl

theorem part_last {α : Type} {l : List α} {a b : Nat} (h : a < b) (le : b ≤ l.length) : part l a b = part l a (b-1) ++ [l[b-1]] := by
  have : b-a = (b-1-a)+1 := by omega
  rw [part,part,this,List.take_succ_eq_append_getElem (by simp; omega)]
  congr 2
  rw [List.getElem_drop]; congr 1; omega

/-- A loop that goes on while `q` holds, up to `stop`. -/
theorem ahead {α : Type} {q : α → Bool} (l : List α) (stop : Std.Usize) (le : stop.val ≤ l.length) {body : Std.Usize → Result (ControlFlow Std.Usize Std.Usize)}
    (go : ∀ (i : Std.Usize) (h : i.val < stop.val), q (l[i.val]) = true → ∃ j : Std.Usize, body i = ok (cont j) ∧ j.val = i.val+1)
    (no : ∀ (i : Std.Usize) (h : i.val < stop.val), q (l[i.val]) = false → body i = ok (done i))
    (out : ∀ i : Std.Usize, ¬ i.val < stop.val → body i = ok (done i)) :
    ∀ i : Std.Usize, i.val ≤ stop.val → ∃ m : Std.Usize, loop body i = ok m ∧ i.val ≤ m.val ∧ m.val ≤ stop.val ∧
      part l i.val m.val = (part l i.val stop.val).takeWhile q ∧ part l m.val stop.val = (part l i.val stop.val).dropWhile q := by
  have main : ∀ (n : Nat) (i : Std.Usize), stop.val - i.val = n → i.val ≤ stop.val → ∃ m : Std.Usize, loop body i = ok m ∧ i.val ≤ m.val ∧ m.val ≤ stop.val ∧
      part l i.val m.val = (part l i.val stop.val).takeWhile q ∧ part l m.val stop.val = (part l i.val stop.val).dropWhile q := by
    intro n
    induction n with
    | zero =>
      intro i e h
      have same : i.val = stop.val := by omega
      refine ⟨i,LoopRounds.last (out i (by omega)),Nat.le_refl _,h,?_,?_⟩
      · rw [← same,part_self]; rfl
      · rw [← same,part_self]; rfl
    | succ n step =>
      intro i e h
      have less : i.val < stop.val := by omega
      cases t : q l[i.val] with
      | false =>
        refine ⟨i,LoopRounds.last (no i less t),Nat.le_refl _,h,?_,?_⟩
        · rw [part_self,part_cons less le,List.takeWhile_cons,t]; rfl
        · rw [part_cons less le,List.dropWhile_cons,t]; rfl
      | true =>
        obtain ⟨j,e1,e2⟩ := go i less t
        obtain ⟨m,m1,m2,m3,m4,m5⟩ := step j (by omega) (by omega)
        refine ⟨m,(LoopRounds.more e1).trans m1,by omega,m3,?_,?_⟩
        · rw [part_cons less le,List.takeWhile_cons,t,part_cons (by omega : i.val < m.val) (by omega),← e2,m4]; rfl
        · rw [part_cons less le,List.dropWhile_cons,t,← e2,m5]; rfl
  exact fun i h => main _ i rfl h

/-- The same backwards. The loop looks at what is before the index. -/
theorem back {α : Type} {q : α → Bool} (l : List α) (start : Std.Usize) {body : Std.Usize → Result (ControlFlow Std.Usize Std.Usize)}
    (go : ∀ (i : Std.Usize) (_ : start.val < i.val) (h : i.val ≤ l.length), q (l[i.val-1]) = true → ∃ j : Std.Usize, body i = ok (cont j) ∧ j.val = i.val-1)
    (no : ∀ (i : Std.Usize) (_ : start.val < i.val) (h : i.val ≤ l.length), q (l[i.val-1]) = false → body i = ok (done i))
    (out : ∀ i : Std.Usize, ¬ start.val < i.val → body i = ok (done i)) :
    ∀ i : Std.Usize, start.val ≤ i.val → i.val ≤ l.length → ∃ m : Std.Usize, loop body i = ok m ∧ start.val ≤ m.val ∧ m.val ≤ i.val ∧
      part l start.val m.val = ((part l start.val i.val).reverse.dropWhile q).reverse := by
  have main : ∀ (n : Nat) (i : Std.Usize), i.val - start.val = n → start.val ≤ i.val → i.val ≤ l.length → ∃ m : Std.Usize, loop body i = ok m ∧ start.val ≤ m.val ∧ m.val ≤ i.val ∧
      part l start.val m.val = ((part l start.val i.val).reverse.dropWhile q).reverse := by
    intro n
    induction n with
    | zero =>
      intro i e h _
      have same : i.val = start.val := by omega
      exact ⟨i,LoopRounds.last (out i (by omega)),h,Nat.le_refl _,by rw [same,part_self]; rfl⟩
    | succ n step =>
      intro i e h le
      have less : start.val < i.val := by omega
      cases t : q l[i.val-1] with
      | false =>
        refine ⟨i,LoopRounds.last (no i less le t),h,Nat.le_refl _,?_⟩
        rw [part_last less le,List.reverse_append,List.reverse_singleton,List.singleton_append,List.dropWhile_cons,t]
        simp
      | true =>
        obtain ⟨j,e1,e2⟩ := go i less le t
        obtain ⟨m,m1,m2,m3,m4⟩ := step j (by omega) (by omega) (by omega)
        refine ⟨m,(LoopRounds.more e1).trans m1,m2,by omega,?_⟩
        rw [m4,part_last less le,List.reverse_append,List.reverse_singleton,List.singleton_append,List.dropWhile_cons,t,e2]
        rfl
  exact fun i h le => main _ i rfl h le
end SliceScan
