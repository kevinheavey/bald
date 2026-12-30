import GcMark
import Straight

/-! An edge of the GC graph is one word. The highest bit says whether the rest numbers
a symbol of the file or a section of it. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
namespace GcEdgeWord
-- Without overflow checks the translation has no debug assertions.
set_option linter.unusedSimpArgs false

/-- The word itself. -/
def Edge.raw (e : bald_gc_edges.GcEdge) : Nat := UScalar.val (ty := .U32) e

theorem Edge.raw_lt (e : bald_gc_edges.GcEdge) : Edge.raw e < 2^32 := UScalar.hBounds (ty := .U32) e

/-- The symbol that an edge refers to, unless it refers to a section. -/
def Edge.global (e : bald_gc_edges.GcEdge) : Option Nat := if 2^31 ≤ Edge.raw e then some (Edge.raw e - 2^31) else none

private theorem top : (1#u32 <<< 31#i32 : Result Std.U32) = ok 2147483648#u32 := by
  rw [Straight.shl _ _ (by decide)]; rfl

private theorem wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp

private theorem clear (e : Std.U32) : e &&& 2147483648#u32 = 0#u32 ↔ e.bv.getLsbD 31 = false := by
  refine (UScalar.eq_equiv_bv_eq _ _).trans ?_
  change e.bv &&& BitVec.twoPow 32 31 = 0#32 ↔ _
  rw [BitVec.and_twoPow]
  cases e.bv.getLsbD 31 <;> decide

theorem Edge.global_exact (e : bald_gc_edges.GcEdge) : ∃ n : Option Std.Usize,
    bald_gc_edges.GcEdge.global_index e = ok n ∧ n.map (·.val) = Edge.global e := by
  change Std.U32 at e
  have bound := e.bv.isLt
  change e.bv.toNat < 2^32 at bound
  have bit : e.bv.getLsbD 31 = decide (2^31 ≤ e.val) := by
    change e.bv.toNat.testBit 31 = decide (2^31 ≤ e.bv.toNat)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    apply propext
    omega
  have tagged : (e &&& 2147483648#u32 != 0#u32) = decide (2^31 ≤ e.val) := by
    have clear := clear e
    rw [← bit]
    cases h : e.bv.getLsbD 31 with
    | false => simpa using clear.mpr h
    | true =>
      have : e &&& 2147483648#u32 ≠ 0#u32 := fun z => by rw [h] at clear; cases clear.mp z
      simpa using this
  have rest : (e &&& ~~~2147483648#u32).val = e.val % 2^31 := by
    change (e.bv &&& ~~~(2147483648#32)).toNat = _
    rw [show ~~~(2147483648#32) = 2147483647#32 by decide,BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 31
  unfold bald_gc_edges.GcEdge.global_index Edge.global Edge.raw
  simp only [bald_gc_edges.GcEdge.GLOBAL_BIT,top,bind_ok,lift,tagged]
  by_cases high : 2^31 ≤ e.val
  · refine ⟨some (UScalar.cast .Usize (e &&& ~~~2147483648#u32)),?_,?_⟩
    · simp only [high,decide_true,core.bool.Bool.then_some,ite_true]
    · simp only [high,ite_true,Option.map_some,Option.some.injEq]
      rw [wide,rest]
      change e.bv.toNat % 2^31 = e.bv.toNat - 2^31
      change 2^31 ≤ e.bv.toNat at high
      omega
  · refine ⟨none,?_,?_⟩
    · simp only [high,decide_false,core.bool.Bool.then_some,Bool.false_eq_true,ite_false]
    · simp only [high,ite_false,Option.map_none]

/-- The edge to a symbol or to its slot. -/
theorem Edge.global_made (n : Std.U32) (small : n.val < 2^31) :
    ∃ e, bald_gc_edges.GcEdge.global_dense n = ok e ∧ Edge.raw e = 2^31 + n.val := by
  have small : n.bv.toNat < 2^31 := small
  have value : (2147483648#u32 ||| n).val = 2^31 + n.val := by
    change (2147483648#32 ||| n.bv).toNat = 2^31 + n.bv.toNat
    rw [BitVec.toNat_or]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 31) small 1).symm
  refine ⟨2147483648#u32 ||| n,?_,value⟩
  obtain ⟨limit,run,is⟩ := Straight.sizeOne 31#i32 (by decide)
  have under : UScalar.cast .Usize n < limit := by
    change (UScalar.cast .Usize n : Std.Usize).val < limit.val
    rw [is]; simpa using small
  simp only [bald_gc_edges.GcEdge.global_dense,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,top,run,
    massert,under,ite_true,bind_ok,lift]

/-- The edge to a section of the file. -/
theorem Edge.local_made (n : Std.U32) (small : n.val < 2^31) : bald_gc_edges.GcEdge.local n = ok n := by
  have low : n &&& 2147483648#u32 = 0#u32 := (clear n).mpr (by
    change n.bv.toNat.testBit 31 = false
    exact Nat.testBit_lt_two_pow small)
  simp only [bald_gc_edges.GcEdge.local,bald_input_types.SectionId.get,bald_gc_edges.GcEdge.GLOBAL_BIT,top,bind_ok,lift,low,
    massert,ite_true]

end GcEdgeWord
