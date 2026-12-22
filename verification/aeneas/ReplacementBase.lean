import StubBytes
import ValidateReplacement

/-! The base recovered from a relocated field is the one that solves the
forward ELF expression, without letting the symbol address wrap. -/
open Aeneas Aeneas.Std Result bald_validate_replacement
namespace ReplacementBase

set_option linter.unusedSimpArgs false

/-- The integer a relocation stores for a symbol address and addend. -/
def Stores : anchor.Field → Int → Prop
  | .Absolute bytes, sum => sum = Stub.unsigned bytes.val
  | .Relative place bytes, sum => sum - place.val = Stub.signed bytes.val

private theorem adds (x y : Std.I128) (lo : -2 ^ 127 ≤ x.val + y.val) (hi : x.val + y.val < 2 ^ 127) :
    ∃ z, x + y = ok z ∧ Std.I128.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have run := Straight.addI x y (by scalar_tac) (by scalar_tac)
  have spec := IScalar.add_equiv x y
  rw [run] at spec
  exact ⟨_,run,rfl,spec.2.1⟩

private theorem subs (x y : Std.I128) (lo : -2 ^ 127 ≤ x.val - y.val) (hi : x.val - y.val < 2 ^ 127) :
    ∃ z, x - y = ok z ∧ Std.I128.wrapping_sub x y = z ∧ z.val = x.val - y.val := by
  obtain ⟨z,run,_⟩ := Straight.result (IScalar.sub_spec (x := x) (y := y) (by scalar_tac) (by scalar_tac))
  have spec := IScalar.sub_equiv x y
  rw [run] at spec
  exact ⟨z,run,((IScalar.eq_equiv_bv_eq _ _).mpr spec.2.2).symm,spec.2.1⟩

private theorem finish (z : Std.I128) (value : Std.U64) (sum : Int) (addend : Std.I64)
    (eq : z.val = sum - addend.val) :
    (do
      let r ← core.convert.num.TryFromU64I128.try_from z
      let o ← core.result.Result.ok r
      let cf ← core.option.Try.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => ok (Std.U64.checked_sub val value)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.FromResidual.from_residual Std.U64 residual) ⦃ result => ∀ base,
      result = some base ↔ base.val + value.val ≤ Std.U64.max ∧
        (base.val + value.val + addend.val : Int) = sum ⦄ := by
  obtain ⟨r,narrow,fits,out⟩ := Straight.result (core.convert.num.TryFromU64I128.try_from.step_spec z)
  simp only [bind_ok,narrow]
  by_cases inside : 0 ≤ z.val ∧ z.val ≤ Std.U64.max
  · obtain ⟨y,rfl,is⟩ := fits inside
    simp only [core.result.Result.ok,bind_ok,core.option.Try.branch,WP.spec_ok]
    intro base
    have h := Std.U64.checked_sub_bv_spec y value
    cases e : Std.U64.checked_sub y value with
    | none => rw [e] at h; simp; omega
    | some b =>
      rw [e] at h
      obtain ⟨le,sum,_⟩ := h
      rw [Option.some.injEq]
      constructor
      · rintro rfl; omega
      · rintro ⟨_,e⟩; exact UScalar.eq_of_val_eq (by omega)
  · rw [out (by omega)]
    simp only [core.result.Result.ok,bind_ok,core.option.Try.branch,
      core.option.FromResidual.from_residual,WP.spec_ok]
    intro base
    simp
    omega

theorem solved (field : anchor.Field) (value : Std.U64) (addend : Std.I64) :
    field.base value addend ⦃ result => ∀ base, result = some base ↔
      base.val + value.val ≤ Std.U64.max ∧ Stores field (base.val + value.val + addend.val) ⦄ := by
  unfold anchor.Field.base
  cases field with
  | Absolute bytes =>
    have read := Stub.word64 bytes
    have wide := core.convert.num.FromI128U64.from_val_eq (core.num.U64.from_le_bytes bytes)
    have bound : (core.num.U64.from_le_bytes bytes).val < 2 ^ 64 := by scalar_tac
    simp only [lift,bind_ok,Stores]
    rw [← read,← wide]
    have wideAdd := core.convert.num.FromI128I64.from_val_eq addend
    have smallAdd : -2 ^ 63 ≤ addend.val ∧ addend.val < 2 ^ 63 := by scalar_tac
    obtain ⟨z,run,wrap,eq⟩ := subs (core.convert.num.FromI128U64.from (core.num.U64.from_le_bytes bytes))
      (core.convert.num.FromI128I64.from addend) (by omega) (by omega)
    simp only [run,wrap,bind_ok]
    exact finish z value _ addend (by omega)
  | Relative place bytes =>
    have read := Stub.offset32 bytes
    have widePlace := core.convert.num.FromI128U64.from_val_eq place
    have wide := core.convert.num.FromI128I32.from_val_eq (core.num.I32.from_le_bytes bytes)
    have bound : place.val < 2 ^ 64 := by scalar_tac
    have small : -2 ^ 31 ≤ (core.num.I32.from_le_bytes bytes).val ∧
      (core.num.I32.from_le_bytes bytes).val < 2 ^ 31 := by scalar_tac
    obtain ⟨t,add,wrapAdd,sum⟩ := adds (core.convert.num.FromI128U64.from place)
      (core.convert.num.FromI128I32.from (core.num.I32.from_le_bytes bytes)) (by omega) (by omega)
    simp only [lift,bind_ok,Stores,add,wrapAdd]
    rw [← read]
    have shape (x : Int) : x - place.val = (core.num.I32.from_le_bytes bytes).val ↔ x = t.val := by omega
    simp only [shape]
    have wideAdd := core.convert.num.FromI128I64.from_val_eq addend
    have smallAdd : -2 ^ 63 ≤ addend.val ∧ addend.val < 2 ^ 63 := by scalar_tac
    obtain ⟨z,run,wrap,eq⟩ := subs t (core.convert.num.FromI128I64.from addend) (by omega) (by omega)
    simp only [run,wrap,bind_ok]
    exact finish z value _ addend (by omega)

#print axioms solved
end ReplacementBase
