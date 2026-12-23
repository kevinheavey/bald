import FreshStore
import LinkRepairRefines

/-! The production full link checks the destination with field_fits
before the write. These are different Rust functions from those in
the replacement writer. -/
open Aeneas Aeneas.Std Result bald_output_apply_util
open LinkLayout LinkRepair.Extracted Relr.Extracted

namespace LinkReference.Fresh
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem narrow (s : Buffer) (i : Std.Usize) (v : Std.U32)
    (room : i.val + 4 ≤ s.val.length) :
    write32_at_off s i v ⦃ b => b.val.map UScalar.val =
      (s.val.take i.val).map UScalar.val ++ Relr.octets 4 v.val ++
        (s.val.drop (i.val+4)).map UScalar.val ⦄ := by
  unfold write32_at_off
  have enough : 4 ≤ s.val.length - i.val := by omega
  step*
  have bytes := octets32 v
  rw [core.num.U32.to_le_bytes, Array.from_val,List.map_map] at bytes
  simp [*, Slice.setSlice!, List.setSlice!, Array.to_slice, Relr.octets]

theorem wide (s : Buffer) (i : Std.Usize) (v : Std.U64)
    (room : i.val + 8 ≤ s.val.length) :
    write64_at_off s i v ⦃ b => b.val.map UScalar.val =
      (s.val.take i.val).map UScalar.val ++ Relr.octets 8 v.val ++
        (s.val.drop (i.val+8)).map UScalar.val ⦄ := by
  unfold write64_at_off
  have enough : 8 ≤ s.val.length - i.val := by omega
  step*
  have bytes := Edit.unsigned v
  rw [core.num.U64.to_le_bytes, Array.from_val,List.map_map] at bytes
  simp [*, Slice.setSlice!, List.setSlice!, Array.to_slice, Relr.octets]

theorem check (x : Std.I64) (z : Int) (val : x.val = signed64 z) (signed : Bool) :
    check_word32 x signed = ok (if (if signed then LinkRepair.Mir.fitsSigned z else
      LinkRepair.Mir.fitsUnsigned z) then .Ok () else .Err ()) := by
  cases signed
  · simp only [check_word32, Bool.false_eq_true,ite_false,core.convert.num.TryFromU32I64.try_from]
    split <;> simp [core.result.Result.is_ok, LinkRepair.Mir.fitsUnsigned, ← val]
    all_goals omega
  · simp [check_word32,check_i32,bald_arithmetic.signed_word32,
      core.convert.num.TryFromI32I64.try_from, LinkRepair.Mir.fitsSigned, ← val]
    split <;> simp [core.option.Option.map,core.option.Option.ok_or,
      check_i32.closure.Insts.CoreOpsFunctionFnOnceTupleU32Tuple.call_once,
      bald_arithmetic.signed_word32.closure.Insts.CoreOpsFunctionFnOnceTupleI32U32.call_once]

theorem relative (symbol : Std.U64) (a : Std.I64) (base off : Std.U64) :
    let z := (((symbol.val : Int) + a.val) % modulus - ((base.val : Int) + off.val) % modulus) % modulus
    pc32_value (UScalar.hcast .I64 symbol) a
      (UScalar.hcast .I64 (core.num.U64.wrapping_add base off)) ⦃ r =>
      if LinkRepair.Mir.fitsSigned z then
        ∃ y, r = .Ok y ∧ y.val = (z % (256^4 : Int)).toNat
      else r = .Err () ⦄ := by
  intro z
  have val : (pc symbol a base off).val = signed64 z := pcEq ..
  unfold pc32_value
  simp only [lift,bind_ok]
  change (do
    let o ← bald_arithmetic.signed_word32 (pc symbol a base off)
    core.option.Option.ok_or o ()) ⦃ _ ⦄
  unfold bald_arithmetic.signed_word32 core.convert.num.TryFromI32I64.try_from
  split
  · have ok : LinkRepair.Mir.fitsSigned z = true := by simp [LinkRepair.Mir.fitsSigned, ← val]; omega
    simp [ok, core.option.Option.ok_or, core.option.Option.map,
      bald_arithmetic.signed_word32.closure.Insts.CoreOpsFunctionFnOnceTupleI32U32.call_once,
      Std.I32.ofInt_val_eq, val]
    exact signed32 z
  · have no : LinkRepair.Mir.fitsSigned z = false := by simp [LinkRepair.Mir.fitsSigned, ← val]; omega
    simp [no, core.option.Option.ok_or, core.option.Option.map]

/-- The width that the code gives each relocation is the one its form needs. -/
theorem width (k : Kind) (ordinary : k ≠ .literal) :
    reloc_width (code k) ⦃ w => w.val = k.form.width ⦄ := by
  cases k with
  | literal => exact absurd rfl ordinary
  | abs64 | pc64 | size64 => change ok 8#usize ⦃ _ ⦄; simp [Kind.form, Form.width]
  | abs16 | pc16 => change ok 2#usize ⦃ _ ⦄; simp [Kind.form, Form.width]
  | abs8 | pc8 => change ok 1#usize ⦃ _ ⦄; simp [Kind.form, Form.width]
  | _ => change ok 4#usize ⦃ _ ⦄; simp [Kind.form, Form.width]

private theorem guardWidth {w : Std.Usize} {r : Std.U32}
    (found : reloc_width r = ok w) (small : w.val ≤ 8)
    (s : Buffer) (i : Std.Usize) (fits : s.val.length + 8 ≤ Std.Usize.max) :
    field_fits s i r ⦃ b => b = decide (i.val + w.val ≤ s.val.length) ⦄ := by
  unfold field_fits
  dsimp only
  split
  · step as ⟨j,hj⟩
    split
    · simp_all
      omega
    · simp only [found,bind_ok]
      step as ⟨k,hk⟩
      simp [hk]
  · simp_all
    omega

theorem bounds (k : Kind) (ordinary : k ≠ .literal) (s : Buffer) (i : Std.Usize)
    (fits : s.val.length + 8 ≤ Std.Usize.max) :
    field_fits s i (code k) ⦃ b => b = decide (i.val + k.form.width ≤ s.val.length) ⦄ := by
  obtain ⟨w,found,val⟩ := returns (width k ordinary)
  have small : k.form.width ≤ 8 := by cases k <;> decide
  simpa only [val] using guardWidth found (by rw [val];exact small) s i fits

end LinkReference.Fresh

#print axioms LinkReference.Fresh.bounds
#print axioms LinkReference.Fresh.relative
#print axioms LinkReference.Fresh.check
#print axioms LinkReference.Fresh.narrow
#print axioms LinkReference.Fresh.wide
