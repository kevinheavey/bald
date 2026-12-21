import WasmCut

/-! The signed displacement and cumulative edit each have 64 bits. The
two intermediate operations stay in range before the checked narrowing,
even when the final byte address would lie outside the unsigned range. -/
open Aeneas Aeneas.Std Result core.convert.num
namespace Wasm.Shift

def value (start : Std.U32) (arg sum : Std.I64) :=
  (start.val : Int) + arg.val - sum.val

theorem wide (start : Std.U32) (arg sum : Std.I64) :
    ∃ a b : Std.I128,
      FromI128U32.from start + FromI128I64.from arg = ok a ∧
      Std.I128.wrapping_add (FromI128U32.from start) (FromI128I64.from arg) = a ∧
      a - IScalar.cast .I128 sum = ok b ∧
      Std.I128.wrapping_sub a (IScalar.cast .I128 sum) = b ∧
      b.val = value start arg sum := by
  have fst := FromI128U32.from_val_eq start
  have snd := FromI128I64.from_val_eq arg
  have cast := IScalar.cast_inBounds_spec .I128 sum (by scalar_tac)
  simp only [lift, WP.spec_ok] at cast
  obtain ⟨a,add,h⟩ := Wasm.Cut.returned (IScalar.add_spec
    (x := FromI128U32.from start) (y := FromI128I64.from arg) (by scalar_tac) (by scalar_tac))
  obtain ⟨b,sub,e⟩ := Wasm.Cut.returned (IScalar.sub_spec
    (x := a) (y := IScalar.cast .I128 sum) (by scalar_tac) (by scalar_tac))
  refine ⟨a,b,add,?_,sub,?_,by rw [value,e,h,fst,snd,cast]⟩
  · have spec := IScalar.add_equiv (FromI128U32.from start) (FromI128I64.from arg)
    rw [add] at spec
    exact (IScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm
  · have spec := IScalar.sub_equiv a (IScalar.cast .I128 sum)
    rw [sub] at spec
    exact (IScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm

abbrev Address := core.result.Result Std.U64 core.num.error.TryFromIntError

def correct (v : Int) (res : Address) : Prop :=
  match res with
  | .Ok x => (x.val : Int) = v
  | .Err _ => v < 0 ∨ (2 : Int)^64 ≤ v

theorem narrow (b : Std.I128) :
    ∃ out, TryFromU64I128.try_from b = ok out ∧ correct b.val out := by
  obtain ⟨out,run,good,bad⟩ := Wasm.Cut.returned (TryFromU64I128.try_from.step_spec b)
  refine ⟨out,run,?_⟩
  by_cases h : 0 ≤ b.val ∧ b.val ≤ Std.U64.max
  · obtain ⟨x,rfl,v⟩ := good h
    exact v
  · rw [bad (by omega)]
    rw [Std.U64.max_eq] at h
    change b.val < 0 ∨ (2 : Int)^64 ≤ b.val
    omega

theorem range (v : Int) (r : Address) (ok : correct v r) :
    (∃ x, r = .Ok x) ↔ 0 ≤ v ∧ v < (2 : Int)^64 := by
  cases r with
  | Ok x =>
    change (x.val : Int) = v at ok
    have lt := x.bv.isLt
    have hi : x.val < 2^UScalarTy.U64.numBits := lt
    rw [UScalarTy.U64_numBits_eq] at hi
    exact iff_of_true ⟨_,rfl⟩ (by omega)
  | Err e =>
    change v < 0 ∨ (2 : Int)^64 ≤ v at ok
    exact iff_of_false (by simp) (by omega)

#print axioms wide
#print axioms narrow
#print axioms range
end Wasm.Shift
