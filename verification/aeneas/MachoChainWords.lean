import OrFields
import MachoChainEncoding
import MachoLinkTablesChainProofs

/-! Bald's words in chained fixups are the ones that the reference linker
writes for the same pointers, and Bald refuses exactly the targets that the
reference refuses. -/
open Aeneas Aeneas.Std Result
open bald_macho_chain_encoding hiding pack
open MachoLink.Tables (pack fits fits_cons fits_nil)
open MachoLink.Tables.Chain (Slot encode payload)
namespace MachoChainWords
set_option linter.unusedSimpArgs false

def auth (a : bald_macho_chain_encoding.Auth) : MachoLink.Auth := ⟨a.key.val % 4,a.diversity.val,a.addr_div⟩

/-- What a prepared pointer says. The top byte of a target is its tag. -/
def slot : PreparedFixupKind → Option bald_macho_chain_encoding.Auth → Slot
  | .Rebase t, a => ⟨false,t.val % 2 ^ 56,t.val / 2 ^ 56,0,a.map auth⟩
  | .Bind r d, a => ⟨true,r.val,0,d.val,a.map auth⟩

/-- The record's number and the addend fit in the word. The linker checks
the number and moves other addends to the record. -/
def Prepared (arm : Bool) (a : Option bald_macho_chain_encoding.Auth) : PreparedFixupKind → Prop
  | .Rebase _ => True
  | .Bind r d => r.val < 2 ^ 24 ∧ MachoLink.Tables.Chain.inline arm (a.map auth) d.val

/-- `run` gives the reference's word, or refuses as the reference does. -/
def Agrees (run : Result (core.result.Result Std.U64 Unfit)) (want : CoreLink.Result Nat) : Prop :=
  ∃ r, run = ok r ∧ match r with
    | .Ok w => want = .ok w.val
    | .Err _ => ∀ w, want ≠ .ok w

private theorem unfit (bits : Std.U32) (small : bits.val < 64) (t : Std.U64) :
    rebase_target_fits bits t = if t.val % 2 ^ 56 < 2 ^ bits.val then ok (.Ok ()) else ok (.Err (.Offset t bits)) := by
  have less : (⟨1#64 <<< (56#i32 : Std.I32).toNat⟩ : Std.U64) - 1#u64 = ok ⟨(1#64 <<< (56#i32 : Std.I32).toNat) - 1#64⟩ :=
    Straight.sub _ _ (by decide)
  have wrap : Std.U64.wrapping_sub (⟨1#64 <<< (56#i32 : Std.I32).toNat⟩ : Std.U64) 1#u64 =
    ⟨(1#64 <<< (56#i32 : Std.I32).toNat) - 1#64⟩ := rfl
  have low : (t.bv &&& ((1#64 <<< (56#i32 : Std.I32).toNat) - 1#64)).toNat = t.val % 2 ^ 56 :=
    OrFields.mask _ _ 56 (by decide)
  have shr (x : Std.U64) : x >>> bits = ok ⟨x.bv >>> bits.val⟩ := Straight.shrBy x bits small
  have one : UScalar.bv (1#u64 : Std.U64) = 1#64 := rfl
  have body : rebase_target_fits bits t = (if (⟨(t.bv &&& ((1#64 <<< (56#i32 : Std.I32).toNat) - 1#64)) >>> bits.val⟩ : Std.U64) != 0#u64
      then ok (core.result.Result.Err (Unfit.Offset t bits)) else ok (core.result.Result.Ok ())) := by
    straight [rebase_target_fits,one,less,wrap,shr,OrFields.shrU64By _ bits small]
  rw [body,OrFields.nonzero,OrFields.high,low]
  have zero : t.val % 2 ^ 56 / 2 ^ bits.val = 0 ↔ t.val % 2 ^ 56 < 2 ^ bits.val :=
    Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)
  by_cases h : t.val % 2 ^ 56 < 2 ^ bits.val
  · simp only [zero.mpr h,h,ite_true]; rfl
  · simp only [ne_eq,zero,h,not_false_eq_true,decide_true,ite_true,ite_false]

/-! What the reference's words come to -/

theorem encodes {arm : Bool} {s : Slot} {next : Nat} {p : List (Nat × Nat)} {w : Nat}
    (parts : payload arm s = .ok p) (inner : fits p)
    (outer : fits (if arm then [(51,pack p),(11,next),(1,s.bind.toNat),(1,s.auth.isSome.toNat)]
      else [(51,pack p),(12,next),(1,s.bind.toNat)]))
    (whole : pack (if arm then [(51,pack p),(11,next),(1,s.bind.toNat),(1,s.auth.isSome.toNat)]
      else [(51,pack p),(12,next),(1,s.bind.toNat)]) = w) : encode arm s next = .ok w := by
  simp only [encode,CoreLink.bind_ok,CoreLink.require_ok,Bool.and_eq_true]
  exact ⟨p,parts,(),⟨inner,outer⟩,congrArg Except.ok whole⟩

private theorem refused {arm : Bool} {s : Slot} {next : Nat}
    (bad : ∀ p, payload arm s = .ok p → fits p = false) (w : Nat) : encode arm s next ≠ .ok w := by
  intro h
  simp only [encode,CoreLink.bind_ok,CoreLink.require_ok,Bool.and_eq_true] at h
  obtain ⟨p,parts,_,⟨inner,_⟩,_⟩ := h
  rw [bad p parts] at inner
  exact absurd inner (by decide)

/-- Check the widths of a word's fields, or add them up. -/
macro "fields" : tactic => `(tactic| (
  simp only [slot,Bool.false_eq_true,ite_false,ite_true,fits_cons,fits_nil,pack,Bool.toNat_false,Bool.toNat_true,
    Option.map_none,Option.map_some,Option.isSome_none,Option.isSome_some,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.reducePow,
    and_true] <;> omega))

private theorem plainRebase (t : Std.U64) (next : Std.U64) (small : next.val < 2 ^ 12) :
    Agrees (bald_macho_chain_encoding.pack (.Rebase t) next) (encode false (slot (.Rebase t) none) next.val) := by
  have some_ : next.bv.toNat = next.val := rfl
  have top : t.val < 2 ^ 64 := t.bv.isLt
  have fit := unfit 36#u32 (by decide) t
  rw [show (36#u32 : Std.U32).val = 36 from rfl] at fit
  split at fit
  · have a : (t.bv &&& 68719476735#64).toNat = t.val % 2 ^ 36 := OrFields.mask _ _ 36 (by decide)
    have b : (t.bv >>> 56 &&& 255#64).toNat = t.val / 2 ^ 56 := by
      rw [OrFields.mask _ _ 8 (by decide),OrFields.high]; change t.val / 2 ^ 56 % 2 ^ 8 = _; omega
    have s1 := OrFields.above (t.bv &&& 68719476735#64) (t.bv >>> 56 &&& 255#64) 36 (by omega) (by omega)
    have s2 := OrFields.above _ next.bv 51 (by rw [s1]; omega) (by omega)
    have same : t.val % 2 ^ 36 = t.val % 2 ^ 56 := by omega
    have tag : t.val / 2 ^ 56 < 2 ^ 8 := by omega
    rw [s1,a,b,some_,same] at s2
    refine ⟨.Ok ⟨t.bv &&& 68719476735#64 ||| (t.bv >>> 56 &&& 255#64) <<< 36 ||| next.bv <<< 51⟩,?_,?_⟩
    · straight [bald_macho_chain_encoding.pack,fit,core.result.Result.Insts.CoreOpsTry.branch]
    · change _ = Except.ok (BitVec.toNat _)
      rw [s2]
      simp only [slot,Option.map_none]
      clear a b s1 s2 same top
      generalize t.val % 2 ^ 56 = low at *
      generalize t.val / 2 ^ 56 = high at *
      exact encodes (p := [(36,low),(8,high),(7,0)]) rfl (by fields) (by fields) (by fields)
  · refine ⟨.Err (.Offset t 36#u32),?_,?_⟩
    · straight [bald_macho_chain_encoding.pack,fit,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,
        core.convert.FromSame.from]
      simp
    · intro w
      refine refused (fun p h => ?_) w
      obtain rfl : _ = p := Except.ok.inj h
      simp only [fits,List.all_cons,Bool.and_eq_false_iff,decide_eq_false_iff_not]
      exact .inl (by assumption)

private theorem plainBind (r : Std.U32) (d : Std.I64) (next : Std.U64) (small : next.val < 2 ^ 12)
    (ready : Prepared false none (.Bind r d)) :
    Agrees (bald_macho_chain_encoding.pack (.Bind r d) next) (encode false (slot (.Bind r d) none) next.val) := by
  have some_ : next.bv.toNat = next.val := rfl
  obtain ⟨few,near⟩ := ready
  simp only [MachoLink.Tables.Chain.inline,Option.map_none,Option.isSome_none,Bool.false_eq_true,ite_false,
    Bool.and_eq_true,decide_eq_true_eq] at near
  have whole : d.bv.toNat = d.val.toNat := by
    have : d.val = d.bv.toInt := rfl
    have := d.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at *
    split_ifs at * <;> omega
  have a : (r.bv.setWidth 64 &&& 16777215#64).toNat = r.val := by
    rw [OrFields.mask _ _ 24 (by decide),BitVec.toNat_setWidth]; change r.val % 2 ^ 64 % 2 ^ 24 = _; omega
  have b : (d.bv &&& 255#64).toNat = d.val.toNat := by rw [OrFields.mask _ _ 8 (by decide),whole]; omega
  have one : (1#64 : BitVec 64).toNat = 1 := rfl
  have s1 := OrFields.above (r.bv.setWidth 64 &&& 16777215#64) (d.bv &&& 255#64) 24 (by omega) (by omega)
  have s2 := OrFields.above _ next.bv 51 (by rw [s1]; omega) (by omega)
  have s3 := OrFields.above _ 1#64 63 (by rw [s2,s1]; omega) (by omega)
  rw [s2,s1,a,b,some_,one] at s3
  refine ⟨.Ok ⟨r.bv.setWidth 64 &&& 16777215#64 ||| (d.bv &&& 255#64) <<< 24 ||| next.bv <<< 51 ||| 1#64 <<< 63⟩,?_,?_⟩
  · straight [bald_macho_chain_encoding.pack,ImportRecordId.raw,core.num.I64.cast_unsigned]
  · change _ = Except.ok (BitVec.toNat _)
    rw [s3]
    clear s1 s2 s3 a b
    refine encodes (p := [(24,r.val),(8,d.val.toNat),(19,0)]) ?_ (by fields) (by fields) (by fields)
    simp [payload,slot,near.1]

/-- The plain 64-bit words, for a stride that `Stride::checked` accepts. -/
theorem plain (kind : PreparedFixupKind) (next : Std.U64) (small : next.val < 2 ^ 12) (ready : Prepared false none kind) :
    Agrees (bald_macho_chain_encoding.pack kind next) (encode false (slot kind none) next.val) := by
  cases kind with
  | Rebase t => exact plainRebase t next small
  | Bind r d => exact plainBind r d next small ready

/-! arm64e -/

private abbrev bit (b : Bool) : BitVec 64 := (UScalar.cast_fromBool .U64 b).bv

private theorem key (k : Std.U8) : (k.bv.setWidth 64 &&& 3#64).toNat = k.val % 4 := by
  have := k.bv.isLt
  rw [OrFields.mask _ _ 2 (by decide),BitVec.toNat_setWidth]; change k.val % 2 ^ 64 % 2 ^ 2 = _; omega

private theorem flag (b : Bool) : (bit b).toNat = b.toNat := by cases b <;> rfl

private theorem order (a b c d e f g : BitVec 64) :
    a ||| (b ||| c ||| d ||| e) ||| (f ||| g) = a ||| b ||| c ||| d ||| f ||| g ||| e := by ac_rfl

/-- The upper half of an authenticated word, for a value in the lower one. -/
private theorem signed (low : BitVec 64) (au : bald_macho_chain_encoding.Auth) (next bind : BitVec 64)
    (few : low.toNat < 2 ^ 32) (small : next.toNat < 2 ^ 11) (one : bind.toNat < 2) :
    (low ||| (au.diversity.bv.setWidth 64 <<< 32 ||| bit au.addr_div <<< 48 |||
      (au.key.bv.setWidth 64 &&& 3#64) <<< 49 ||| 1#64 <<< 63) ||| (next <<< 51 ||| bind <<< 62)).toNat =
    low.toNat + 2 ^ 32 * au.diversity.val + 2 ^ 48 * au.addr_div.toNat + 2 ^ 49 * (au.key.val % 4) +
      2 ^ 51 * next.toNat + 2 ^ 62 * bind.toNat + 2 ^ 63 := by
  have sorted : low ||| (au.diversity.bv.setWidth 64 <<< 32 ||| bit au.addr_div <<< 48 |||
      (au.key.bv.setWidth 64 &&& 3#64) <<< 49 ||| 1#64 <<< 63) ||| (next <<< 51 ||| bind <<< 62) =
    low ||| au.diversity.bv.setWidth 64 <<< 32 ||| bit au.addr_div <<< 48 |||
      (au.key.bv.setWidth 64 &&& 3#64) <<< 49 ||| next <<< 51 ||| bind <<< 62 ||| 1#64 <<< 63 := order ..
  have d : (au.diversity.bv.setWidth 64).toNat = au.diversity.val := by
    have := au.diversity.bv.isLt
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have ds : au.diversity.val < 2 ^ 16 := au.diversity.bv.isLt
  have a := flag au.addr_div
  have av : au.addr_div.toNat < 2 := by cases au.addr_div <;> decide
  have k := key au.key
  have ks : au.key.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have w : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [sorted]
  generalize au.key.val % 4 = kv at *
  generalize au.diversity.val = dv at *
  generalize au.addr_div.toNat = dav at *
  have s1 := OrFields.above low (au.diversity.bv.setWidth 64) 32 few (by omega)
  have s2 := OrFields.above _ (bit au.addr_div) 48 (by rw [s1]; omega) (by omega)
  have s3 := OrFields.above _ (au.key.bv.setWidth 64 &&& 3#64) 49 (by rw [s2,s1]; omega) (by omega)
  have s4 := OrFields.above _ next 51 (by rw [s3,s2,s1]; omega) (by omega)
  have s5 := OrFields.above _ bind 62 (by rw [s4,s3,s2,s1]; omega) (by omega)
  have s6 := OrFields.above _ 1#64 63 (by rw [s5,s4,s3,s2,s1]; omega) (by omega)
  rw [s6,s5,s4,s3,s2,s1,d,a,k,w,Nat.mul_one]

private theorem number (r : Std.U32) (few : r.val < 2 ^ 24) : (r.bv.setWidth 64 &&& 16777215#64).toNat = r.val := by
  rw [OrFields.mask _ _ 24 (by decide),BitVec.toNat_setWidth]; change r.val % 2 ^ 64 % 2 ^ 24 = _; omega

private theorem armRebase (t : Std.U64) (au : Option bald_macho_chain_encoding.Auth) (next : Std.U64) (small : next.val < 2 ^ 11) :
    Agrees (pack_arm64e (.Rebase t) au next) (encode true (slot (.Rebase t) au) next.val) := by
  have some_ : next.bv.toNat = next.val := rfl
  have zero : (bit false).toNat = 0 := rfl
  have one : (bit true).toNat = 1 := rfl
  have top : t.val < 2 ^ 64 := t.bv.isLt
  cases au with
  | none =>
    have fit := unfit 43#u32 (by decide) t
    rw [show (43#u32 : Std.U32).val = 43 from rfl] at fit
    split at fit
    · have a : (t.bv &&& 8796093022207#64).toNat = t.val % 2 ^ 43 := OrFields.mask _ _ 43 (by decide)
      have b : (t.bv >>> 56 &&& 255#64).toNat = t.val / 2 ^ 56 := by
        rw [OrFields.mask _ _ 8 (by decide),OrFields.high]; change t.val / 2 ^ 56 % 2 ^ 8 = _; omega
      have s1 := OrFields.above (t.bv &&& 8796093022207#64) (t.bv >>> 56 &&& 255#64) 43 (by omega) (by omega)
      have s2 := OrFields.above _ next.bv 51 (by rw [s1]; omega) (by omega)
      have s3 := OrFields.above _ (bit false) 62 (by rw [s2,s1]; omega) (by omega)
      have same : t.val % 2 ^ 43 = t.val % 2 ^ 56 := by omega
      have tag : t.val / 2 ^ 56 < 2 ^ 8 := by omega
      rw [s2,s1,a,b,some_,same,zero,BitVec.or_assoc] at s3
      refine ⟨.Ok ⟨t.bv &&& 8796093022207#64 ||| (t.bv >>> 56 &&& 255#64) <<< 43 |||
        (next.bv <<< 51 ||| bit false <<< 62)⟩,?_,?_⟩
      · straight [pack_arm64e,fit,core.result.Result.Insts.CoreOpsTry.branch]
      · change _ = Except.ok (BitVec.toNat _)
        rw [s3]
        simp only [slot,Option.map_none]
        clear a b s1 s2 s3 same top
        generalize t.val % 2 ^ 56 = low at *
        generalize t.val / 2 ^ 56 = high at *
        exact encodes (p := [(43,low),(8,high)]) rfl (by fields) (by fields) (by fields)
    · refine ⟨.Err (.Offset t 43#u32),?_,?_⟩
      · straight [pack_arm64e,fit,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,
          core.convert.FromSame.from]
        simp
      · intro w
        refine refused (fun p h => ?_) w
        obtain rfl : _ = p := Except.ok.inj h
        simp only [fits,List.all_cons,Bool.and_eq_false_iff,decide_eq_false_iff_not]
        exact .inl (by assumption)
  | some a =>
    by_cases few : t.val < 2 ^ 32
    · have sum := signed t.bv a next.bv (bit false) few small (by decide)
      rw [zero,some_,show t.bv.toNat = t.val from rfl] at sum
      have none_ : (⟨t.bv >>> 32⟩ : Std.U64) = 0#u64 := UScalar.eq_of_val_eq (by
        change (t.bv >>> 32).toNat = 0
        rw [OrFields.high]; change t.val / 2 ^ 32 = 0; omega)
      refine ⟨.Ok ⟨_⟩,?_,Eq.trans ?_ (congrArg Except.ok sum.symm)⟩
      · straight [pack_arm64e,auth_bits]
        have none_ : (⟨t.bv >>> (32#i32 : Std.I32).toNat⟩ : Std.U64) = 0#u64 := none_
        simp only [none_,bne_self_eq_false,Bool.false_eq_true,ite_false]
        rfl
      · have v : t.val % 2 ^ 56 = t.val := by omega
        have h : t.val / 2 ^ 56 = 0 := by omega
        have ds : a.diversity.val < 2 ^ 16 := a.diversity.bv.isLt
        have av : a.addr_div.toNat < 2 := by cases a.addr_div <;> decide
        have ks : a.key.val % 4 < 4 := Nat.mod_lt _ (by decide)
        simp only [slot,Option.map_some,v,h]
        refine encodes (p := [(32,t.val),(16,(auth a).diversity),(1,(auth a).address.toNat),(2,(auth a).key)]) rfl ?_ ?_ ?_ <;>
          simp only [auth] <;> fields
    · refine ⟨.Err (.Authenticated t),?_,?_⟩
      · have some_ : (⟨t.bv >>> 32⟩ : Std.U64) ≠ 0#u64 := fun e => by
          have e : (t.bv >>> 32).toNat = 0 := congrArg UScalar.val e
          rw [OrFields.high] at e; change t.val / 2 ^ 32 = 0 at e; omega
        straight [pack_arm64e]
        have some_ : (⟨t.bv >>> (32#i32 : Std.I32).toNat⟩ : Std.U64) ≠ 0#u64 := some_
        simp only [bne_iff_ne.mpr some_,ite_true]
      · intro w
        refine refused (fun p h => ?_) w
        simp only [slot,payload,Option.map_some,CoreLink.bind_ok,CoreLink.require_ok,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨_,⟨_,h⟩,e⟩ := h
        obtain rfl := Except.ok.inj e
        simp only [fits,List.all_cons,Bool.and_eq_false_iff,decide_eq_false_iff_not]
        have h := of_decide_eq_true h
        exact .inl (by omega)

private theorem armBind (r : Std.U32) (d : Std.I64) (au : Option bald_macho_chain_encoding.Auth) (next : Std.U64) (small : next.val < 2 ^ 11)
    (ready : Prepared true au (.Bind r d)) :
    Agrees (pack_arm64e (.Bind r d) au next) (encode true (slot (.Bind r d) au) next.val) := by
  have some_ : next.bv.toNat = next.val := rfl
  have zero : (bit false).toNat = 0 := rfl
  have one : (bit true).toNat = 1 := rfl
  obtain ⟨few,near⟩ := ready
  have n := number r few
  cases au with
  | none =>
    simp only [MachoLink.Tables.Chain.inline,Option.map_none,Option.isSome_none,Bool.false_eq_true,ite_false,
      ite_true] at near
    have twos : MachoLink.Tables.twos 19 d.val < 2 ^ 19 := (MachoLink.Tables.untwos_twos 18 near).2
    have b : (d.bv &&& 524287#64).toNat = MachoLink.Tables.twos 19 d.val := by
      rw [OrFields.mask _ _ 19 (by decide)]
      simp only [MachoLink.Tables.signedFits,Bool.and_eq_true,decide_eq_true_eq] at near
      have v : d.val = d.bv.toInt := rfl
      have := d.bv.isLt
      rw [BitVec.toInt_eq_toNat_cond] at v
      simp only [MachoLink.Tables.twos]
      split_ifs at * <;> omega
    have s1 := OrFields.above (r.bv.setWidth 64 &&& 16777215#64) (d.bv &&& 524287#64) 32 (by omega) (by omega)
    have s2 := OrFields.above _ next.bv 51 (by rw [s1]; omega) (by omega)
    have s3 := OrFields.above _ (bit true) 62 (by rw [s2,s1]; omega) (by omega)
    rw [s2,s1,n,b,some_,one,BitVec.or_assoc] at s3
    refine ⟨.Ok ⟨_⟩,?_,Eq.trans ?_ (congrArg Except.ok s3.symm)⟩
    · straight [pack_arm64e,ImportRecordId.raw,core.num.I64.cast_unsigned]
    · clear s1 s2 s3 b n
      simp only [slot,Option.map_none]
      refine encodes (p := [(24,r.val),(8,0),(19,MachoLink.Tables.twos 19 d.val)]) ?_ (by fields) (by fields) (by fields)
      simp [payload,near]
  | some a =>
    simp only [MachoLink.Tables.Chain.inline,Option.map_some,Option.isSome_some,ite_true,decide_eq_true_eq] at near
    have sum := signed (r.bv.setWidth 64 &&& 16777215#64) a next.bv (bit true) (by omega) small (by decide)
    rw [one,some_,n] at sum
    refine ⟨.Ok ⟨_⟩,?_,Eq.trans ?_ (congrArg Except.ok sum.symm)⟩
    · straight [pack_arm64e,auth_bits,ImportRecordId.raw]
    · have ds : a.diversity.val < 2 ^ 16 := a.diversity.bv.isLt
      have av : a.addr_div.toNat < 2 := by cases a.addr_div <;> decide
      have ks : a.key.val % 4 < 4 := Nat.mod_lt _ (by decide)
      simp only [slot,Option.map_some,near]
      refine encodes (p := [(24,r.val),(8,0),(16,(auth a).diversity),(1,(auth a).address.toNat),(2,(auth a).key)]) rfl
        ?_ ?_ ?_ <;> simp only [auth] <;> fields

/-- The arm64e words, for a stride that `Stride::checked` accepts. -/
theorem arm64e (kind : PreparedFixupKind) (au : Option bald_macho_chain_encoding.Auth) (next : Std.U64)
    (small : next.val < 2 ^ 11) (ready : Prepared true au kind) :
    Agrees (pack_arm64e kind au next) (encode true (slot kind au) next.val) := by
  cases kind with
  | Rebase t => exact armRebase t au next small
  | Bind r d => exact armBind r d au next small ready

#print axioms plain
#print axioms arm64e

end MachoChainWords
