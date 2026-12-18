import Auth
import DynBackendAuthMir
import DynWireRefines

/-! Authenticated RELR can replace a RELA only for a backed even site,
with the appropriate kind and a signed 32-bit addend. Check the two Rust
entry points and the update that makes fallback permanent. -/
open Aeneas Aeneas.Std Result bald_aarch64_pauth_got

namespace Relr.Dynamic.Backend.Auth.Extracted
set_option maxHeartbeats 3000000

private theorem signedWord (x : Std.U64) :
    (UScalar.hcast .I64 x).val = signed x.val := by
  rw [UScalar.hcast_val_eq]
  change Int.bmod x.val (2^64) = _
  simp only [Int.bmod, signed]
  split <;> omega

private theorem signedAddend (x : Std.I64) :
    signed (IScalar.hcast .U64 x).val = signed x.val := by
  rw [IScalar.hcast_val_eq]
  change signed ((x.val % (2^64 : Int)).toNat : Int) = _
  unfold signed
  omega

private theorem narrow (x : Std.U64) :
    (do let r ← core.convert.num.TryFromI32I64.try_from (UScalar.hcast .I64 x)
        core.result.Result.is_ok r) = ok (fits x.val) := by
  unfold core.convert.num.TryFromI32I64.try_from
  split <;> rename_i h <;> simp only [signedWord] at h <;>
    simp [fits, core.result.Result.is_ok] <;> omega

theorem packable (a v : Std.U64) :
    bald_aarch64_auth_relr.packable a v = ok ((a.val % 2 == 0) && fits v.val) := by
  simp only [bald_aarch64_auth_relr.packable, lift, bind_ok, narrow]
  split <;> simp_all [UScalar.eq_equiv]

theorem got (r : bald_aarch64_pauth_got.bald_elf_abi.Rela) (backed : Bool) :
    packed backed r = ok (Mir.packGot backed (r.r_info.val % 2^32) r.r_offset.val (fits r.r_addend.val)) := by
  obtain ⟨k,h,e⟩ := Wire.Extracted.kind ⟨r.r_offset,r.r_info,r.r_addend⟩
  change bald_aarch64_pauth_got.bald_elf_abi.Rela.rtype r = ok k at h
  change k.val = r.r_info.val % 2^32 at e
  have f : fits (IScalar.hcast .U64 r.r_addend).val = fits r.r_addend.val := by
    unfold fits
    rw [signedAddend]
  simp only [packed, h, lift, bind_ok, packable, f]
  simp [bald_aarch64_pauth.R_AARCH64_AUTH_RELATIVE,
    UScalar.eq_equiv, e, Mir.packGot]
  split_ifs <;> simp_all

def rel : bald_pauth_data.Kind → Bool
  | .Relative => true
  | _ => false

theorem data (r : bald_pauth_data.Record) :
    r.packable = ok (Mir.packData (rel r.kind) r.alignment.val r.address.val (fits r.addend.val)) := by
  have e : bald_pauth_data.Kind.Insts.CoreCmpPartialEqKind.eq r.kind .Relative = ok (rel r.kind) := by
    cases r.kind <;> simp [bald_pauth_data.Kind.Insts.CoreCmpPartialEqKind.eq,
      Discriminant.read_discriminant, bald_pauth_data.Kind.read_discriminant, rel]
  simp only [bald_pauth_data.Record.packable, lift, bind_ok, e, narrow]
  split_ifs <;> simp_all [Mir.packData, UScalar.eq_equiv]

abbrev State := bald_aarch64_auth_relr.State

theorem active (s : State) :
    s.active = ok (s.section.isSome && !s.fallback) := by
  simp [bald_aarch64_auth_relr.State.active, core.option.Option.is_some]
  cases s.section <;> rfl

def hints (h : bald_aarch64_auth_relr.Hints) : Hints :=
  ⟨h.bytes.val,h.packed.val,h.fallback⟩

def advance (s : State) (a r p : Std.U64) : Result (Hints × Bool) := do
  let (h,b) ← s.next_hints a r p
  ok (hints h,b)

theorem next (s : State) (a r p : Std.U64) :
    advance s a r p = ok (retry ⟨a.val,s.packed.val,s.fallback⟩ r.val p.val) := by
  cases hf : s.fallback <;>
    simp [advance, bald_aarch64_auth_relr.State.next_hints, hf, retry, Mir.shrink, Mir.fits,
      UScalar.eq_equiv, core.cmp.impls.OrdU64.max, hints]
  all_goals split_ifs <;> simp_all <;> try omega
  all_goals
    have hp : ¬p.val < s.packed.val := by omega
    by_cases he : p.val = s.packed.val <;>
      simp [he, hp] <;> omega

theorem reserve {T : Type} (create : core.ops.function.FnOnce T Std.U64
    bald_layout_merge_types.OutputSectionId) (h : bald_aarch64_auth_relr.Hints) (f : T) :
    bald_aarch64_auth_relr.State.reserve create h f =
      (if h.bytes.val = 0 then ok (⟨none,h.packed,h.fallback,none⟩ : State) else do
        let id ← create.call_once f h.bytes
        ok (⟨some id,h.packed,h.fallback,none⟩ : State)) := by
  simp [bald_aarch64_auth_relr.State.reserve, core.bool.Bool.then, UScalar.eq_equiv,
    bald_aarch64_auth_relr.State.reserve.closure.Insts.CoreOpsFunctionFnOnceTupleOutputSectionId.call_once]
  split_ifs <;> simp [bind_tc_eq]

#print axioms packable
#print axioms data
#print axioms got
#print axioms active
#print axioms reserve
#print axioms next

end Relr.Dynamic.Backend.Auth.Extracted
