import LinkRepairStore

open Aeneas Aeneas.Std Result bald_elf_replace_reloc
open LinkLayout Relr.Store

namespace LinkRepair.Extracted

def word (symbol : Std.U64) (a : Std.I64) :=
  core.num.I64.wrapping_add (UScalar.hcast .I64 symbol) a

def pc (symbol : Std.U64) (a : Std.I64) (base off : Std.U64) :=
  core.num.I64.wrapping_sub (word symbol a) (UScalar.hcast .I64 (core.num.U64.wrapping_add base off))

theorem wordEq (symbol : Std.U64) (a : Std.I64) :
    (word symbol a).val = signed64 ((symbol.val + a.val) % modulus) := by
  simp [word, signed64, Int.bmod, modulus]
  split_ifs <;> omega

theorem pcEq (symbol : Std.U64) (a : Std.I64) (base off : Std.U64) :
    (pc symbol a base off).val =
      signed64 (((symbol.val + a.val) % modulus - ((base.val : Int) + off.val) % modulus) % modulus) := by
  simp [pc, wordEq, signed64, Int.bmod, modulus, Std.U64.size, Std.U64.numBits]
  split_ifs <;> omega

theorem signed32 (x : Int) :
    (signed64 x % 2^32).toNat = (x % (256^4 : Int)).toNat := by
  unfold signed64 modulus
  split <;> omega

theorem signedWide (x : Int) :
    (signed64 x % 2^64).toNat = (x % (256^8 : Int)).toNat := by
  unfold signed64 modulus
  split <;> omega

set_option maxRecDepth 4096 in
private theorem rangeMessage :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr "a PC-relative relocation is out of range") = ok "a PC-relative relocation is out of range" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "a PC-relative relocation is out of range" := by rw [← he]; decide +kernel
  rw [h]

theorem relative (x : Std.I64) (z : Int) (val : x.val = signed64 z) :
    pc32 x ⦃ r =>
      if Mir.fitsSigned z then
        ∃ y, r = .Ok y ∧ y.val = (z % (256^4 : Int)).toNat
      else ∃ msg, r = .Err msg ⦄ := by
  unfold pc32 bald_arithmetic.signed_word32 core.convert.num.TryFromI32I64.try_from
  split
  · rename_i fit
    have ok : Mir.fitsSigned z = true := by simp [Mir.fitsSigned, ← val]; omega
    simp [ok, core.option.Option.ok_or_else, core.option.Option.map,
      bald_arithmetic.signed_word32.closure.Insts.CoreOpsFunctionFnOnceTupleI32U32.call_once,
      Std.I32.ofInt_val_eq, val]
    exact signed32 z
  · rename_i fit
    have no : Mir.fitsSigned z = false := by simp [Mir.fitsSigned, ← val]; omega
    simp [no, core.option.Option.ok_or_else, core.option.Option.map,
      pc32.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once, core.convert.IntoFrom.into,
      rangeMessage]

end LinkRepair.Extracted
