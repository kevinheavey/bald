import Straight
import OutputPlt

/-! The check that every stub of x86-64 reaches its word. Bald refuses a link if it fails. -/
open Aeneas Aeneas.Std Result bald_output_plt
namespace StubReach

private theorem plus (x y : Std.I128) (lo : -2^127 ≤ x.val+y.val) (hi : x.val+y.val < 2^127) :
    ∃ z, x+y = ok z ∧ Std.I128.wrapping_add x y = z ∧ z.val = x.val+y.val := by
  have lo' : IScalar.min .I128 ≤ x.val+y.val := by rw [IScalar.min]; exact lo
  have hi' : x.val+y.val ≤ IScalar.max .I128 := by rw [IScalar.max]; change _ ≤ (2 : Int)^127-1; omega
  obtain ⟨z,run,v⟩ := Straight.result (IScalar.add_spec lo' hi')
  have made := Straight.addI x y lo' hi'
  rw [run] at made
  have made : z = ⟨x.bv+y.bv⟩ := by simpa using made
  exact ⟨z,run,made.symm,v⟩

/-- `disp32` always answers, and yes exactly if 32 bits hold the distance from both ends of the code to both ends of the words. -/
theorem disp32_exact (code slots : bald_layout_merge_types.OutputSection) :
    reach.disp32 code slots = ok (decide (code.addr.val+code.size.val ≤ slots.addr.val+2^31 ∧ slots.addr.val+slots.size.val < code.addr.val+2^31)) := by
  have wide (x : Std.U64) : (core.convert.num.FromI128U64.from x).val = (x.val : Int) := by simp
  have small (x : Std.U64) : x.val < 2^64 := x.hBounds
  have a := small code.addr; have b := small code.size; have c := small slots.addr; have d := small slots.size
  obtain ⟨p,p1,p2,pv⟩ := Straight.minusI128 (core.convert.num.FromI128U64.from slots.addr) (core.convert.num.FromI128U64.from code.addr)
    (by rw [wide,wide]; omega) (by rw [wide,wide]; omega)
  rw [wide,wide] at pv
  obtain ⟨low,q1,q2,qv⟩ := Straight.minusI128 p (core.convert.num.FromI128U64.from code.size) (by rw [wide]; omega) (by rw [wide]; omega)
  rw [wide] at qv
  obtain ⟨r,r1,r2,rv⟩ := plus (core.convert.num.FromI128U64.from slots.addr) (core.convert.num.FromI128U64.from slots.size)
    (by rw [wide,wide]; omega) (by rw [wide,wide]; omega)
  rw [wide,wide] at rv
  obtain ⟨high,s1,s2,sv⟩ := Straight.minusI128 r (core.convert.num.FromI128U64.from code.addr) (by rw [wide]; omega) (by rw [wide]; omega)
  rw [wide] at sv
  have least : (core.convert.num.FromI128I32.from core.num.I32.MIN).val = -2^31 := by decide +kernel
  have most : (core.convert.num.FromI128I32.from core.num.I32.MAX).val = 2^31-1 := by decide +kernel
  have run := And.intro (And.intro p1 p2) (And.intro (And.intro q1 q2) (And.intro (And.intro r1 r2) (And.intro s1 s2)))
  unfold reach.disp32
  simp only [lift,bind_ok,run]
  split <;> rename_i h
  · rw [ge_iff_le,IScalar.le_equiv,least] at h
    rw [show decide (high ≤ core.convert.num.FromI128I32.from core.num.I32.MAX) = decide (high.val ≤ 2^31-1) by
      rw [decide_eq_decide,IScalar.le_equiv,most]]
    exact congrArg ok (decide_eq_decide.mpr (by omega))
  · rw [ge_iff_le,IScalar.le_equiv,least] at h
    exact congrArg ok (by symm; rw [decide_eq_false_iff_not]; omega)

#print axioms disp32_exact
end StubReach
