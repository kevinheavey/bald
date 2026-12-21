import Ident

/-! The independent byte grammar accepts only the ten decimal and
twelve hexadecimal letters. In particular a raw high byte is never
a digit, regardless of which UTF-8 sequence contains it. -/
open Aeneas Aeneas.Std Result ident
namespace Wasm.Identifier

def nibble (x : Std.U8) : Option Nat :=
  if 48 ≤ x.val ∧ x.val ≤ 57 then some (x.val - 48)
  else if 97 ≤ x.val ∧ x.val ≤ 102 then some (x.val - 97 + 10)
  else if 65 ≤ x.val ∧ x.val ≤ 70 then some (x.val - 65 + 10)
  else none

theorem valid {x : Std.U8} {n : Nat} (h : nibble x = some n) : n < 16 := by
  unfold nibble at h
  split_ifs at h <;> simp at h <;> omega

def byteOf (n : Nat) : Std.U8 := ⟨n⟩

theorem byteVal (n : Nat) (lt : n < 256) : (byteOf n).val = n := by
  change (BitVec.ofNat 8 n).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt lt

theorem classify (x : Std.U8) :
    (if core.num.radix.digit x.val < 16 then some (core.num.radix.digit x.val) else none) =
      nibble x := by
  unfold core.num.radix.digit nibble
  split_ifs <;> first | omega | rfl | (congr 1;omega)

theorem digit (x : Std.U8) :
    hex_pair.closure.Insts.CoreOpsFunctionFnTupleU8OptionU8.call () x =
      ok ((nibble x).map byteOf) := by
  simp only [hex_pair.closure.Insts.CoreOpsFunctionFnTupleU8OptionU8.call,
    core.char.convert.FromCharU8.from,bind_ok,core.char.methods.Char.to_digit,
    core.char.convert.FromCharU8.value,ite_eq_left (show 2 ≤ (16#u32).val ∧ (16#u32).val ≤ 36 by decide),
    ← classify]
  split
  · rename_i h
    change core.num.radix.digit x.val < 16 at h
    simp only [ite_eq_left h,bind_ok,core.option.Option.map,
      bind_tc_ok,
      hex_pair.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32U8.call_once,
      Option.map_some,Result.ok.injEq,Option.some.injEq]
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,byteVal _ (by omega)]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  · rename_i h
    change ¬ core.num.radix.digit x.val < 16 at h
    simp only [ite_eq_right h,bind_ok,core.option.Option.map,Option.map_none]

#print axioms digit

end Wasm.Identifier
