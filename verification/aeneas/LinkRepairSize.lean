import LinkRepairRefines

open Aeneas Aeneas.Std Result bald_elf_replace_reloc
open LinkLayout Relr.Store

namespace LinkRepair.Extracted

private def sizeWord (lld : Bool) (x : Std.I64) : Result (Option Std.U32) :=
  if lld then bald_arithmetic.signed_word32 x else do
    let r ← core.convert.num.TryFromU32I64.try_from x
    core.result.Result.ok r

private theorem sizeWord_eq (lld : Bool) (x : Std.I64) (z : Int) (val : x.val = signed64 z) :
    sizeWord lld x ⦃ result =>
      if fits32 (!lld) z then
        ∃ w, result = some w ∧ w.val = (z % (256^4 : Int)).toNat
      else result = none ⦄ := by
  cases lld
  · simp only [sizeWord,Bool.false_eq_true,↓reduceIte,Bool.not_false,fits32]
    unfold core.convert.num.TryFromU32I64.try_from
    split
    · have yes : Mir.fitsUnsigned z = true := by simp [Mir.fitsUnsigned,← val]; omega
      simp [yes]
      have h := signed32 z
      rw [← val] at h
      omega
    · have no : Mir.fitsUnsigned z = false := by simp [Mir.fitsUnsigned,← val]; omega
      simp [no]
  · simp only [sizeWord,↓reduceIte,Bool.not_true,fits32,Bool.false_eq_true]
    unfold bald_arithmetic.signed_word32 core.convert.num.TryFromI32I64.try_from
    split
    · have yes : Mir.fitsSigned z = true := by simp [Mir.fitsSigned,← val]; omega
      simp [yes,core.option.Option.map,
        bald_arithmetic.signed_word32.closure.Insts.CoreOpsFunctionFnOnceTupleI32U32.call_once,
        Std.I32.ofInt_val_eq,val]
      exact signed32 z
    · have no : Mir.fitsSigned z = false := by simp [Mir.fitsSigned,← val]; omega
      simp [no,core.option.Option.map]

set_option maxRecDepth 4096 in
private theorem sizeMessage :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr "out of range for R_X86_64_SIZE32") = ok "out of range for R_X86_64_SIZE32" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "out of range for R_X86_64_SIZE32" := by rw [← he]; decide +kernel
  rw [h]

private def storeSize (lld : Bool) (s : Buffer) (i : Std.Usize) (x : Std.I64) : Result Reply := do
  let word ← sizeWord lld x
  let result ← core.option.Option.ok_or word (toStr "out of range for R_X86_64_SIZE32")
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | core.ops.control_flow.ControlFlow.Continue w => finish (write32 s i w)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Option bald_elf_replace_reloc.Dynamic) alloc.string.String.Insts.CoreConvertFromShared0Str residual
    ok (err,s)

private theorem store_eq (lld : Bool) (loc : Nat) (s : Buffer) (i : Std.Usize)
    (x : Std.I64) (z : Int) (val : x.val = signed64 z) :
    storeSize lld s i x ⦃ r => effect s loc i.val (emit loc i.val s.val.length 4 (fits32 (!lld) z) z) r ⦄ := by
  obtain ⟨word,run,spec⟩ := returns (sizeWord_eq lld x z val)
  split at spec <;> rename_i cond
  · obtain ⟨w,rfl,h⟩ := spec
    simp [storeSize,run,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,cond]
    exact finish32 loc s i w z h
  · subst word
    simp [storeSize,run,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,cond,emit,effect,sizeMessage]

private theorem size_sum (x : Std.U64) (a : Std.I64) :
    (core.num.U64.wrapping_add x (IScalar.hcast .U64 a)).val =
      (((x.val : Int) + a.val) % modulus).toNat := by
  simp [modulus,Std.U64.size,Std.U64.numBits]
  omega

private theorem size_cast (x : Std.U64) (a : Std.I64) :
    (UScalar.hcast .I64 (core.num.U64.wrapping_add x (IScalar.hcast .U64 a))).val =
      signed64 (((x.val : Int) + a.val) % modulus) := by
  simp [signed64, Int.bmod, modulus, Std.U64.size, Std.U64.numBits]
  split_ifs <;> omega

/- Translated SIZE32 and SIZE64 stores agree with the shared field
contract on every non-import target, including overflow and short slices. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem size_writer (wide : Bool) (loc : Nat) (s : Buffer) (base off : Std.U64)
    (exec : Bool) (a : Std.I64) (t : Target) (c : Context)
    (plain : t.import = none) (host : off.val ≤ Std.Usize.max) :
    bald_elf_replace_reloc.apply s base exec ((if wide then 33#u32 else 32#u32),off,a) t c ⦃ r =>
      effect s loc off.val (Mir.run (if wide then .size64 else if c.lld then .signed32 else .size32)
        loc s.val.length base.val off.val t.size.val a.val) r ⦄ := by
  obtain ⟨i,cast,pos⟩ := castPos off host
  unfold bald_elf_replace_reloc.apply
  dsimp only [Aeneas.Std.uncurry]
  simp only [cast,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_ok]
  rw [← pos]
  cases wide <;> simp only [plain,core.option.Option.is_some,Bool.false_eq_true,↓reduceIte,
    core.num.U64.wrapping_add_signed,bind_ok]
  · have spec := store_eq c.lld loc s i _ _ (size_cast t.size a)
    cases h : c.lld <;> rw [h] at spec <;> exact spec
  · apply finish64
    rw [size_sum]
    simp [modulus]

def operandValue (k : Kind) (t : Target) : Std.U64 :=
  if k.isSize then t.size else t.address

/-- An ordinary target supplies two independent inputs. Only SIZE32
uses a different range check in LLD mode. -/
theorem writer_all (k : Kind) (other : k ≠ .literal) (loc : Nat) (s : Buffer) (base off : Std.U64)
    (exec : Bool) (a : Std.I64) (t : Target) (c : Context) (weak : t.weak_undefined → t.address.val = 0)
    (plain : t.import = none) (fixed : c.pie = false) (mode : k = .size32 → c.lld = false)
    (host : off.val ≤ Std.Usize.max) :
    bald_elf_replace_reloc.apply s base exec (code k, off, a) t c ⦃ r =>
      effect s loc off.val (Mir.run k loc s.val.length base.val off.val
        (operandValue k t).val a.val) r ⦄ := by
  cases h : k.isSize with
  | false =>
    simp only [operandValue,h,Bool.false_eq_true,ite_false]
    exact writer k other h loc s base off exec a t c weak plain fixed host
  | true =>
    have cases' : k = .size32 ∨ k = .size64 := by cases k <;> simp_all [Kind.isSize]
    rcases cases' with rfl | rfl
    · have proof := size_writer false loc s base off exec a t c plain host
      rw [mode rfl] at proof
      exact proof
    · exact size_writer true loc s base off exec a t c plain host

#print axioms writer_all
#print axioms size_writer
end LinkRepair.Extracted
