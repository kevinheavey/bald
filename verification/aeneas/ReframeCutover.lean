import ReframeRoute
import ReframeStride

/-! The stride oracle computes its answer from the ordinal and displacement.
It never inspects a section, searches for one or uses the destination map. -/
open Aeneas Aeneas.Std Result reframe
namespace Wasm.Cutover
open Reframe

def formula (n edge x : Nat) : Option Nat :=
  let i := x / 8
  let d := x % 8
  if i ≥ n ∨ d ≥ width edge i ∨ d = 1 then none
  else some (i*12 + 9 + d + (if d = 0 then 0 else 1))

theorem inside {n edge : Nat} (bounds : Bounds n edge) (m : Layout)
    (q : OldOffset) (mem : q.val / 8 < n) :
    destination m q (row edge (q.val/8)) =
      if q.val % 8 = 1 then none
      else some (q.val/8*12 + 9 + q.val%8 + (if q.val%8 = 0 then 0 else 1)) := by
  have room := bounds.room
  simp only [destination,row,Bool.not_false,ite_true,payload,address]
  simp only [word_val (x := 8*(q.val/8)) (by omega),word_val (x := 8*(q.val/8)+2) (by omega),
    word_val (x := 12*(q.val/8)+9) (by omega),word_val (x := 12*(q.val/8)+9+3) (by omega)]
  split_ifs <;> (try simp) <;> omega

theorem computed {n edge : Nat} (bounds : Bounds n edge) (fits : n ≤ Std.Usize.max)
    (q : OldOffset) :
    answer (layout n edge fits) q = formula n edge q.val := by
  rw [answer,ordinal bounds]
  split
  · rename_i ok
    rw [Option.bind_some,inside bounds _ q ok.1]
    unfold formula
    simp [Nat.not_le.mpr ok.1,Nat.not_le.mpr ok.2]
  · rename_i bad
    have miss : q.val / 8 ≥ n ∨ q.val % 8 ≥ width edge (q.val / 8) ∨ q.val % 8 = 1 := by omega
    simp only [Option.bind_none,formula,ite_eq_left miss]

/-- WAS1.caller, including both 32 and 33 entries and each possible
endpoint. All larger and smaller representable layouts are covered too. -/
theorem cutover (n edge : Nat) (bounds : Bounds n edge) (fits : n ≤ Std.Usize.max)
    (q : OldOffset) :
    (layout n edge fits).offset q ⦃ out => out.map UScalar.val = formula n edge q.val ⦄ := by
  have maps : Maps (layout n edge fits) := by
    constructor <;> simp [layout,alloc.collections.btree.map.Ordered]
  have safe : Fits (layout n edge fits) := by simp [Fits,layout]
  rw [← computed bounds fits]
  exact resolve (ordered bounds fits) maps safe q

#print axioms ordinal
#print axioms cutover

end Wasm.Cutover
