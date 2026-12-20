import SpanShape
import LinkAllocationRefines

/-! Follow the checked subtraction, closure and both error arms of
Cursor::take_tail. The mask rounds down only after subtracting size. -/
open Aeneas Aeneas.Std Result bald_elf_replace_spans cursor OverflowMode
namespace LinkAllocation.Extracted

private theorem roundDown (x a : Std.U64) (pow : Mir.power a.val) :
    Cursor.take_tail.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once a x
      ⦃ y => y.val = x.val - x.val % a.val ⦄ := by
  have pos : 0 < a.val :=
    Nat.pos_of_isPowerOfTwo (by rw [← power,decide_eq_true_eq] at pow; exact pow)
  obtain ⟨k,run,hk,_⟩ := returns (UScalar.sub_spec (x := a) (y := 1#u64) (by scalar_tac))
  simp [Cursor.take_tail.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once,
    sub64 run,lift,hk,invert,mask_down (x := x.val) x.bv.isLt pow]

theorem tail (c : Cursor) (n a : Std.U64) (valid : c.next ≤ c.end) :
    c.take_tail n a ⦃ out => result out = suffix (project c) n.val a.val ⦄ := by
  obtain ⟨msg,failed,_⟩ := returns (full c n c.next valid)
  simp only [Cursor.take_tail,core.num.U64.is_power_of_two,UScalar.is_power_of_two,
    power,bind_ok,failed]
  split
  case isFalse =>
    rename_i no
    simp [result,suffix,no]
  rename_i pow
  have diff := Std.U64.checked_sub_bv_spec c.end n
  cases h : Std.U64.checked_sub c.end n with
  | none =>
    rw [h] at diff
    simp only at diff
    simp [lift,core.option.Option.map,result,suffix,project,Nat.not_le.mpr diff]
  | some x =>
    rw [h] at diff
    simp only at diff
    obtain ⟨p,run,eq⟩ := returns (roundDown x a pow)
    have mapped : core.option.Option.map
        Cursor.take_tail.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 (some x) a =
        ok (some p) := by
      simp only [core.option.Option.map,run]
      exact bind_ok p (fun v => ok (some v))
    simp only [lift,bind_ok,mapped]
    split
    · rename_i fits
      have ge : c.next.val ≤ p.val := fits
      simp [result,suffix,project,pow,diff.1,← diff.2.1,← eq,ge]
    · rename_i tooSmall
      have lt : ¬ c.next.val ≤ p.val := tooSmall
      simp [result,suffix,project,pow,diff.1,← diff.2.1,← eq,lt]

#print axioms tail

end LinkAllocation.Extracted
