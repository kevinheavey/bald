import BaldElfRelr.Funs

/-! X10 and X11 start at two identical evaluated data records and one
backed GOT record. Keep the packed count distinct from the number of
different addresses. The schema is an arbitrary opaque word. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.AuthSites
open auth

def fits (v : Std.I64) : Bool := decide (-2147483648 ≤ v.val ∧ v.val < 2147483648)

def data (v : Std.I64) (schema : Std.U64) : Record :=
  ⟨.Relative, 4096#u64, 8#u64, IScalar.hcast .U64 v, schema, 8#u64⟩

def got (addr : Std.U64) (v : Std.I64) : auth.Rela :=
  ⟨addr, 1041#u64, v⟩

theorem placed (v : Std.I64) (schema : Std.U64) :
    Record.placed .Relative 4096#u64 8#u64 (IScalar.hcast .U64 v) schema 8#u64 =
      ok (data v schema) := rfl

private theorem roundTrip (v : Std.I64) :
    UScalar.hcast .I64 (IScalar.hcast .U64 v) = v := by
  have eq : (UScalar.hcast .I64 (IScalar.hcast .U64 v)).bv = v.bv := by
    rw [UScalar.hcast_bv_eq, IScalar.hcast_bv_eq]
    change (v.bv.signExtend 64).setWidth 64 = _
    simp
  exact IScalar.eq_of_val_eq (congrArg BitVec.toInt eq)

private theorem narrow (x : Std.I64) :
    (do let r ← core.convert.num.TryFromI32I64.try_from x
        core.result.Result.is_ok r) = ok (fits x) := by
  unfold core.convert.num.TryFromI32I64.try_from
  split <;> simp [fits, core.result.Result.is_ok] <;> omega

theorem dataPacks (v : Std.I64) (w : Std.U64) :
    (data v w).packable = ok (fits v) := by
  have kind : Kind.Insts.CoreCmpPartialEqKind.eq .Relative .Relative = ok true := by
    simp [Kind.Insts.CoreCmpPartialEqKind.eq]
  simp only [Record.packable, data, kind, lift, bind_ok, roundTrip, narrow]
  rfl

theorem gotPacks (addr : Std.U64) (v : Std.I64) (enabled : Bool)
    (even : addr.val % 2 = 0) :
    bald_aarch64_pauth_got.packed enabled (got addr v) = ok (enabled && fits v) := by
  have tag : (got addr v).rtype = ok R_AARCH64_AUTH_RELATIVE := by
    have mask : 1041#u64 &&& core.convert.num.FromU64U32.from core.num.U32.MAX = 1041#u64 :=
      by decide +kernel
    simp only [got, auth.Rela.rtype, lift, bind_ok, mask,
      core.convert.num.TryFromU32U64.try_from, core.num.tryFromUScalar]
    rw [ite_eq_left (show (1041#u64).val ≤ UScalar.max .U32 by scalar_tac), bind_ok]
    unfold core.result.Result.expect R_AARCH64_AUTH_RELATIVE
    rfl
  have bit : addr &&& 1#u64 = 0#u64 := by
    apply UScalar.eq_of_val_eq
    change (addr.bv &&& (1 : BitVec 64)).toNat = 0
    rw [BitVec.toNat_and]
    exact (Nat.and_one_is_mod _).trans even
  cases enabled
  · simp [bald_aarch64_pauth_got.packed]
  simp only [bald_aarch64_pauth_got.packed, tag, bind_ok, ↓reduceIte]
  simp [lift, packable, got, bit, roundTrip, narrow]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem residual (v : Std.I64) (w : Std.U64) (enabled : Bool) :
    (data v w).remaining_relocation () enabled =
      ok (.Ok (if enabled && fits v then none else some (got 4096#u64 v))) := by
  have emitted : (data v w).relocation () = ok (.Ok (some (got 4096#u64 v))) := by
    have shift : (0#u64 <<< 32#i32) = ok 0#u64 := by rfl'
    have wrap : Std.U64.wrapping_shl 0#u64 (IScalar.hcast .U32 32#i32) = 0#u64 := by decide +kernel
    have info : 0#u64 ||| core.convert.num.FromU64U32.from R_AARCH64_AUTH_RELATIVE = 1041#u64 :=
      by decide +kernel
    simp only [Record.relocation, data, lift, roundTrip, bind_ok, got]
    first
    | rw [shift, bind_ok, info]
    | rw [wrap, info]
  cases enabled <;> cases h : fits v <;> simp [Record.remaining_relocation, dataPacks, h, emitted]

#print axioms dataPacks
#print axioms gotPacks
#print axioms residual
end Relr.Extracted.AuthSites
