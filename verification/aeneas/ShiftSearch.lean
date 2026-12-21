import Coordinate
import WasmPrevious
import ShiftEdits

/-! Relate the two callbacks to the signed input offset. The cast to
usize is performed only in the nonnegative arm. -/
open Aeneas Aeneas.Std Result coordinate
namespace Wasm.Shift

abbrev probe := coordinate.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeI64Bool
abbrev load := coordinate.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeI64

def selected (arg : Std.I64) (rows : Slice Row) :=
  (latest arg rows.val).getD 0#i64

theorem test (arg : Std.I64) (pos : 0 ≤ arg.val) (fits : arg.val ≤ Std.Usize.max) (r : Row) :
    probe.call_mut arg r = ok (active arg r,arg) := by
  obtain ⟨i,v⟩ := r
  have cast := IScalar.hcast_inBounds_spec .Usize arg ⟨pos,by rw [UScalar.max_USize_eq]; exact fits⟩
  simp only [lift,WP.spec_ok] at cast
  have eq : i.val ≤ (IScalar.hcast .Usize arg).val ↔ (i.val : Int) ≤ arg.val := by omega
  simp [coordinate.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeI64Bool.call_mut,
    active,lift,-IScalar.hcast_val_eq,eq]

theorem read (rows : Slice Row) (i : Std.Usize) (r : Row) (inside : rows.val[i.val]? = some r) :
    load.call_once rows i = ok r.2 := by
  obtain ⟨valid,rfl⟩ := List.getElem?_eq_some_iff.mp inside
  obtain ⟨_,run,rfl⟩ := Cut.returned (Slice.index_usize_spec rows i valid)
  simp [coordinate.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeI64.call_once,run,uncurry]

theorem negative (arg : Std.I64) (rows : Slice Row) (neg : arg.val < 0) :
    selected arg rows = 0#i64 := by
  have empty : rows.val.filter (active arg) = [] := by
    simp only [List.filter_eq_nil_iff,active]
    intro x _
    simp
    omega
  simp [selected,latest,Cut.latest,empty]

theorem choose (arg : Std.I64) (rows : Slice Row) (order : sorted rows.val)
    (pos : 0 ≤ arg.val) (fits : arg.val ≤ Std.Usize.max) :
    ∃ n, core.slice.Slice.partition_point probe rows arg = ok n ∧
      core.option.Option.map_or load (Std.Usize.checked_sub n 1#usize) 0#i64 rows =
        ok (selected arg rows) := by
  have ord := ordered arg order
  obtain ⟨n,run,len⟩ := Cut.partition probe arg (active arg) rows ord (test arg pos fits)
  have hit := Cut.prior ord n len
  refine ⟨n,run,?_⟩
  cases h : Std.Usize.checked_sub n 1#usize with
  | none =>
    rw [h] at hit
    simp [core.option.Option.map_or,selected,latest,show Cut.latest _ _ = none from hit]
  | some i =>
    rw [h] at hit
    obtain ⟨r,atI,picked,_⟩ := hit
    rw [selected,latest,picked]
    exact read _ _ _ atI

#print axioms test
#print axioms read
#print axioms negative
#print axioms choose
end Wasm.Shift
