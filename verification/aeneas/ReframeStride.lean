import ReframeCases
import ReframeOrder

/-! The independent stride oracle for WAS1.caller. The old section at
ordinal 15 may end anywhere from 124 to 128, inclusive. -/
open Aeneas Aeneas.Std Result reframe
namespace Wasm.Cutover
open Reframe

def width (edge i : Nat) := if i = 15 then edge - 120 else 6

structure Bounds (n edge : Nat) : Prop where
  low : 124 ≤ edge
  high : edge ≤ 128
  room : 12*n+9 < 2^64

theorem word_val {x : Nat} (small : x < 2^64) : (word x).val = x := by
  rw [word,Std.U64.ofNatCore,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt small]

variable {n edge : Nat}

theorem widths (bounds : Bounds n edge) (i : Nat) :
    4 ≤ width edge i ∧ width edge i ≤ 8 := by
  have lo := bounds.low
  have hi := bounds.high
  unfold width
  split <;> omega

theorem ends (bounds : Bounds n edge) {i : Nat} (mem : i < n) :
    (row edge i).old.start.val = 8*i ∧
    (row edge i).old.end.val = 8*i + width edge i := by
  have room := bounds.room
  have lo := bounds.low
  have hi := bounds.high
  simp only [row,width]
  rw [word_val (by omega),word_val (by split <;> omega)]
  split <;> omega

theorem ordered (bounds : Bounds n edge) (fits : n ≤ Std.Usize.max) :
    Ordered (layout n edge fits).sections.val := by
  simp only [layout,alloc.vec.Vec.from_val,Ordered]
  constructor
  · intro s mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    obtain ⟨start,stop⟩ := ends bounds (List.mem_range.mp hi)
    rw [start,stop]
    omega
  · rw [List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j hi hj lt
    have limit := (widths bounds i).2
    rw [(ends bounds (List.mem_range.mp hi)).2,(ends bounds (List.mem_range.mp hj)).1]
    omega

theorem rowHit (bounds : Bounds n edge) (q : OldOffset) {i : Nat} (mem : i < n) :
    hit q (row edge i) = true ↔ i = q.val / 8 ∧ q.val % 8 < width edge i := by
  have limit := (widths bounds i).2
  obtain ⟨start,stop⟩ := ends bounds mem
  rw [hit,decide_eq_true_eq,start,stop]
  omega

theorem ordinal (bounds : Bounds n edge) (fits : n ≤ Std.Usize.max) (q : OldOffset) :
    (layout n edge fits).sections.val.find? (hit q) =
      if q.val / 8 < n ∧ q.val % 8 < width edge (q.val / 8)
      then some (row edge (q.val / 8)) else none := by
  simp only [layout,alloc.vec.Vec.from_val]
  split
  · rename_i inside
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨(rowHit bounds q inside.1).mpr ⟨rfl,inside.2⟩,q.val/8,by simpa using inside.1,
      by simp,?_⟩
    intro j hj
    have mem := Nat.lt_trans hj inside.1
    have skip : hit q (row edge j) ≠ true := fun yes => (Nat.ne_of_lt hj) ((rowHit bounds q mem).mp yes).1
    simp [Bool.eq_false_iff.mpr skip]
  · rename_i outside
    rw [List.find?_eq_none]
    intro s mem found
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hi
    obtain ⟨rfl,ok⟩ := (rowHit bounds q lt).mp found
    exact outside ⟨lt,ok⟩

end Wasm.Cutover
