import LeFields
import PeRelocField
import PeLinkReloc

/-! The bytes of a relocated field. A successful write changes these bytes
alone, and a refused one changes nothing. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field bald_pe_reloc_field.bald_pe_output_field
open PeLink.Reloc (low extend Fit)
namespace PeField
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- The little-endian number in `n` bytes from `p`. -/
def word (l : List Std.U8) (p n : Nat) : Nat := Stub.unsigned ((l.drop p).take n)

/-- `b` is `a` with `v` in the `n` bytes from `p`. -/
structure Stored (a b : Slice Std.U8) (p n v : Nat) : Prop where
  length : b.val.length = a.val.length
  value : word b.val p n = v
  others : ∀ i, i < p ∨ p + n ≤ i → b.val[i]? = a.val[i]?

/-- What an edit does. `new` gives the number that replaces the one in the
field, or `none` for a refusal. -/
def Edited (a b : Slice Std.U8) (p n : Nat) (r : core.result.Result Unit Failure) (new : Nat → Option Nat) : Prop :=
  match if p + n ≤ a.val.length then new (word a.val p n) else none with
  | some v => r = .Ok () ∧ Stored a b p n v
  | none => (∃ e, r = .Err e) ∧ b = a

theorem unsigned_lt (l : List Std.U8) : Stub.unsigned l < 256 ^ l.length := by
  induction l with
  | nil => simp [Stub.unsigned]
  | cons x xs ih =>
    have : x.val < 256 := x.bv.isLt
    rw [Stub.unsigned,List.length_cons,Nat.pow_succ]
    omega

theorem word_lt (l : List Std.U8) (p n : Nat) : word l p n < 256 ^ n :=
  (unsigned_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp))

theorem inside (N : Std.Usize) {n : Nat} (is : N.val = n) (file : Slice Std.U8) (p : Std.Usize)
    (room : p.val + n ≤ file.val.length) :
    ∃ a back, output_field N file p = ok (.Ok a,back) ∧ Stub.unsigned a.val = word file.val p.val n ∧
      back (.Ok a) = file ∧ ∀ b, Stored file (back (.Ok b)) p.val n (Stub.unsigned b.val) := by
  subst is
  have small : N.val ≤ (file.drop p).val.length := by simp; omega
  have start : p ≤ file.length := by simp only [Slice.length]; omega
  refine ⟨_,_,by
    simp only [output_field,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut,
      core.slice.Slice.first_chunk_mut,start,small,bind_ok,uncurry,↓reduceIte,↓reduceDIte]; rfl,?_,?_,?_⟩
  · simp [word]
  · apply Slice.ext
    simp
  · intro b
    have nb : b.val.length = N.val := by simp
    have shape : ∀ s : Slice Std.U8, s.val = file.val.take p.val ++ (b.val ++ file.val.drop (p.val + N.val)) →
        Stored file s p.val N.val (Stub.unsigned b.val) := by
      intro s is
      have np : (file.val.take p.val).length = p.val := by simp; omega
      refine ⟨by rw [is]; simp; omega,?_,?_⟩
      · rw [word,is,List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le (by omega),List.nil_append,
          List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
      · intro i out
        rw [is]
        rcases out with h | h
        · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt h]
        · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),List.getElem?_drop]
          congr 1; omega
    apply shape
    have fits : N.val + (file.val.length - (p.val + N.val)) = file.val.length - p.val := by omega
    simp [fits]

theorem outside (N : Std.Usize) (file : Slice Std.U8) (p : Std.Usize) (room : ¬p.val + N.val ≤ file.val.length) :
    ∃ back, output_field N file p = ok (.Err (.Outside N),back) ∧ ∀ r, back r = file := by
  by_cases start : p ≤ file.length
  · have small : ¬N.val ≤ (file.drop p).val.length := by
      have : p.val ≤ file.val.length := start
      simp; omega
    refine ⟨_,by
      simp only [output_field,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut,
        core.slice.Slice.first_chunk_mut,start,small,bind_ok,uncurry,↓reduceIte,↓reduceDIte]; rfl,?_⟩
    intro r
    apply Slice.ext
    simp
  · refine ⟨_,by
      simp only [output_field,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut,
        start,bind_ok,uncurry,↓reduceIte]; rfl,?_⟩
    intro r
    rfl

/-- Follow Rust's `?` and the borrow of the field through the generated code. -/
macro "follow" "[" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$fs,*,lift,bind_ok,bind_tc_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch_mut,
    core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame,core.convert.FromSame.from,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,↓reduceIte]
  try rfl))

theorem stored {file : Slice Std.U8} {p n v : Nat} {after : Slice Std.U8} {new : Nat → Option Nat}
    (room : p + n ≤ file.val.length) (is : new (word file.val p n) = some v) (h : Stored file after p n v) :
    Edited file after p n (.Ok ()) new := by
  simp only [Edited,room,is,ite_true,true_and]; exact h

theorem refused {file after : Slice Std.U8} {p n : Nat} {e : Failure} {new : Nat → Option Nat}
    (is : p + n ≤ file.val.length → new (word file.val p n) = none) (h : after = file) :
    Edited file after p n (.Err e) new := by
  have : (if p + n ≤ file.val.length then new (word file.val p n) else none) = none := by
    split <;> simp_all
  simp only [Edited,this]; exact ⟨⟨e,rfl⟩,h⟩

/-! Numbers and their bytes -/

private theorem natCast {m n : Nat} (h : m = n) (x : BitVec m) : (x.cast h).toNat = x.toNat := by
  subst n; rfl

theorem to8 (v : Std.U8) : Stub.unsigned (core.num.U8.to_le_bytes v).val = v.val := by
  change _ = v.bv.toNat
  rw [← LeFields.value (by decide) v.bv]; simp [core.num.U8.to_le_bytes]

theorem from16 (a : Std.Array Std.U8 2#usize) : (core.num.U16.from_le_bytes a).val = Stub.unsigned a.val := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 16).toNat = _
  rw [natCast,Stub.little]

theorem low_nat (n x : Nat) : low n (x : Int) = x % 2 ^ n := by
  rw [low]; norm_cast

/-- The low bits of a two's complement number. -/
theorem low_int {n : Nat} (b : BitVec n) : low n b.toInt = b.toNat := by
  rw [low,BitVec.toInt_eq_toNat_bmod,Int.bmod_emod,← Int.natCast_emod,Nat.mod_eq_of_lt b.isLt]
  rfl

theorem toI32 (v : Std.I32) : Stub.unsigned (core.num.I32.to_le_bytes v).val = low 32 v.val := by
  change _ = low 32 v.bv.toInt
  rw [low_int,← LeFields.value (by decide) v.bv]; simp [core.num.I32.to_le_bytes]

theorem extend_int {n : Nat} (b : BitVec n) : b.toInt = extend n b.toNat := by
  rw [BitVec.toInt_eq_toNat_cond,extend]

theorem fromI16 (a : Std.Array Std.U8 2#usize) : (core.num.I16.from_le_bytes a).val = extend 16 (Stub.unsigned a.val) := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 16).toInt = _
  rw [extend_int,natCast,Stub.little]

theorem fromI32 (a : Std.Array Std.U8 4#usize) : (core.num.I32.from_le_bytes a).val = extend 32 (Stub.unsigned a.val) := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 32).toInt = _
  rw [extend_int,natCast,Stub.little]

/-- Cutting an integer to a narrower type keeps its low bits. -/
theorem low_cut {m n : Nat} (b : BitVec m) (le : n ≤ m) : (b.signExtend n).toNat = low n b.toInt := by
  rw [BitVec.signExtend_eq_setWidth_of_le _ le,BitVec.toNat_setWidth,low,BitVec.toInt_eq_toNat_bmod]
  have d : ((2 ^ n : Nat) : Int) ∣ ((2 ^ m : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 le)
  rw [← Int.emod_emod_of_dvd _ d,Int.bmod_emod,Int.emod_emod_of_dvd _ d,← Int.natCast_emod]
  rfl

theorem cut32 (v : Std.I128) : (IScalar.hcast .U32 v).val = low 32 v.val := low_cut v.bv (by decide)
theorem cut32' (v : Std.I64) : (IScalar.hcast .U32 v).val = low 32 v.val := low_cut v.bv (by decide)
theorem cut16 (v : Std.I128) : (IScalar.hcast .U16 v).val = low 16 v.val := low_cut v.bv (by decide)
theorem cut8 (v : Std.I128) : (IScalar.hcast .U8 v).val = low 8 v.val := low_cut v.bv (by decide)

/-- The field that holds `v`, if it fits. -/
def fitted (fit : Fit) (n : Nat) (v : Int) : Option Nat := if fit.holds n v then some (low n v) else none

theorem window (a b v : Std.I128) : core.ops.range.Range.contains core.cmp.PartialOrdI128 core.cmp.PartialOrdI128
    core.cmp.PartialOrdI128 {start := a, «end» := b} v = ok (decide (a.val ≤ v.val ∧ v.val < b.val)) := by
  by_cases h : a.val ≤ v.val <;>
    simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI128.le,core.cmp.impls.PartialOrdI128.lt,h]

theorem window64 (a b v : Std.I64) : core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
    core.cmp.PartialOrdI64 {start := a, «end» := b} v = ok (decide (a.val ≤ v.val ∧ v.val < b.val)) := by
  by_cases h : a.val ≤ v.val <;>
    simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI64.le,core.cmp.impls.PartialOrdI64.lt,h]

/-- What a helper that is given the field does with it. -/
def Filled (a b : Std.Array Std.U8 4#usize) (r : core.result.Result Unit Failure) (new : Option Nat) : Prop :=
  match new with
  | some v => r = .Ok () ∧ Stub.unsigned b.val = v
  | none => (∃ e, r = .Err e) ∧ b = a

theorem castI32 (v : Std.I128) : low 32 (IScalar.cast .I32 v).val = low 32 v.val :=
  (low_int _).trans (low_cut v.bv (by decide))
theorem castI32' (v : Std.I64) : low 32 (IScalar.cast .I32 v).val = low 32 v.val :=
  (low_int _).trans (low_cut v.bv (by decide))

theorem checked_u32_error (a : Std.Array Std.U8 4#usize) (v : Std.I128) :
    ∃ r b, write_checked_u32 a v = ok (r,b) ∧ Filled a b r (fitted .either 32 v.val) ∧
      ∀ e, r = .Err e → e = .Overflow v := by
  have run : ∀ x y : Std.I128, x.val = -2147483648 → y.val = 4294967296 →
      decide (x.val ≤ v.val ∧ v.val < y.val) = Fit.either.holds 32 v.val := by
    intro x y hx hy
    rw [hx,hy]; simp only [Fit.holds,decide_eq_decide]; omega
  by_cases fits : Fit.either.holds 32 v.val = true
  · refine ⟨.Ok (),core.num.U32.to_le_bytes (IScalar.hcast .U32 v),?_,?_,nofun⟩
    · straight [write_checked_u32,window]
      rw [run _ _ (by decide) (by decide)]
      simp only [fits,ite_true]
    · simp only [Filled,fitted,fits,ite_true,LeFields.value32,cut32,and_self]
  · refine ⟨.Err (.Overflow v),a,?_,?_,fun _ h => by cases h; rfl⟩
    · straight [write_checked_u32,window]
      rw [run _ _ (by decide) (by decide)]
      simp only [fits,Bool.false_eq_true,ite_false]
    · simp [Filled,fitted,fits]

theorem checked_u32 (a : Std.Array Std.U8 4#usize) (v : Std.I128) :
    ∃ r b, write_checked_u32 a v = ok (r,b) ∧ Filled a b r (fitted .either 32 v.val) :=
  let ⟨r,b,run,h,_⟩ := checked_u32_error a v
  ⟨r,b,run,h⟩

theorem checked_i32 (a : Std.Array Std.U8 4#usize) (v : Std.I128) :
    ∃ r b, write_checked_i32 a v = ok (r,b) ∧ Filled a b r (fitted .signed 32 v.val) := by
  have run : ∀ x y : Std.I128, x.val = -2147483648 → y.val = 2147483648 →
      decide (x.val ≤ v.val ∧ v.val < y.val) = Fit.signed.holds 32 v.val := by
    intro x y hx hy
    rw [hx,hy]; simp only [Fit.holds,decide_eq_decide]; omega
  by_cases fits : Fit.signed.holds 32 v.val = true
  · refine ⟨.Ok (),core.num.I32.to_le_bytes (IScalar.cast .I32 v),?_,?_⟩
    · straight [write_checked_i32,window]
      rw [run _ _ (by decide) (by decide)]
      simp only [fits,ite_true]
    · simp only [Filled,fitted,fits,ite_true,toI32,castI32,and_self]
  · refine ⟨.Err (.Overflow v),a,?_,?_⟩
    · straight [write_checked_i32,window]
      rw [run _ _ (by decide) (by decide)]
      simp only [fits,Bool.false_eq_true,ite_false]
    · simp [Filled,fitted,fits]

/-- Finish a function that passes its field to such a helper. -/
theorem filled {file : Slice Std.U8} {p : Nat} {a b : Std.Array Std.U8 4#usize} {r : core.result.Result Unit Failure}
    {back : core.result.Result (Std.Array Std.U8 4#usize) Failure → Slice Std.U8} {new : Nat → Option Nat}
    (room : p + 4 ≤ file.val.length) (value : Stub.unsigned a.val = word file.val p 4)
    (same : back (.Ok a) = file) (put : ∀ b, Stored file (back (.Ok b)) p 4 (Stub.unsigned b.val))
    (h : Filled a b r (new (Stub.unsigned a.val))) : Edited file (back (.Ok b)) p 4 r new := by
  rw [value] at h
  unfold Filled at h
  split at h
  · obtain ⟨rfl,is⟩ := h
    exact stored room ‹_› (is ▸ put b)
  · obtain ⟨⟨e,rfl⟩,rfl⟩ := h
    exact refused (fun _ => ‹_›) same

/-! Sums of 128 bits, which hold every sum of a few 64-bit numbers -/

private theorem fits128 {a : Int} (h : -2 ^ 100 ≤ a ∧ a < 2 ^ 100) :
    IScalar.min .I128 ≤ a ∧ a ≤ IScalar.max .I128 := by
  rw [IScalar.min,IScalar.max]
  change -(2 : Int) ^ 127 ≤ a ∧ a ≤ (2 : Int) ^ 127 - 1
  omega

theorem plus {a b : Int} (x y : Std.I128) (hx : x.val = a) (hy : y.val = b) (h : -2 ^ 100 ≤ a + b ∧ a + b < 2 ^ 100) :
    ∃ z, x + y = ok z ∧ Std.I128.wrapping_add x y = z ∧ z.val = a + b := by
  subst hx hy
  have run := Straight.addI x y (fits128 h).1 (fits128 h).2
  have := IScalar.add_equiv x y
  rw [run] at this
  exact ⟨_,run,rfl,this.2.1⟩

theorem minus {a b : Int} (x y : Std.I128) (hx : x.val = a) (hy : y.val = b) (h : -2 ^ 100 ≤ a - b ∧ a - b < 2 ^ 100) :
    ∃ z, x - y = ok z ∧ Std.I128.wrapping_sub x y = z ∧ z.val = a - b := by
  subst hx hy
  exact Straight.minusI128 x y (by omega) (by omega)

theorem plus64 {a b : Int} (x y : Std.I64) (hx : x.val = a) (hy : y.val = b) (h : -2 ^ 63 ≤ a + b ∧ a + b < 2 ^ 63) :
    ∃ z, x + y = ok z ∧ Std.I64.wrapping_add x y = z ∧ z.val = a + b := by
  subst hx hy
  exact Straight.plusI64 x y (by omega) (by omega)

theorem minus64 {a b : Int} (x y : Std.I64) (hx : x.val = a) (hy : y.val = b) (h : -2 ^ 63 ≤ a - b ∧ a - b < 2 ^ 63) :
    ∃ z, x - y = ok z ∧ Std.I64.wrapping_sub x y = z ∧ z.val = a - b := by
  subst hx hy
  have lo : IScalar.min .I64 ≤ x.val - y.val := by rw [IScalar.min]; exact h.1
  have hi : x.val - y.val ≤ IScalar.max .I64 := by rw [IScalar.max]; change _ ≤ (2 : Int) ^ 63 - 1; omega
  obtain ⟨z,run,v⟩ := Straight.result (IScalar.sub_spec lo hi)
  have := IScalar.sub_equiv x y
  rw [run] at this ⊢
  exact ⟨z,rfl,((IScalar.eq_equiv_bv_eq _ _).mpr this.2.2).symm,v⟩

theorem negate {t} (x : IScalar t) (h : 0 < x.val) :
    ∃ y, -. x = ok y ∧ IScalar.wrapping_neg x = y ∧ y.val = -x.val := by
  have ne : x.val ≠ IScalar.min t := by
    have : (0 : Int) < 2 ^ (t.numBits - 1) := by positivity
    rw [IScalar.min]; omega
  obtain ⟨y,run,is⟩ := Straight.result (IScalar.neg_step x ne)
  refine ⟨y,run,(IScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_toInt_eq ?_),is⟩
  have e : y.bv.toInt = -x.bv.toInt := is
  have := y.bv.toInt_eq_toNat_bmod
  change (-x.bv).toInt = y.bv.toInt
  rw [BitVec.toInt_neg,← e,BitVec.toInt_bmod_cancel]

theorem nat64 (x : Std.U64) : (core.convert.num.FromI128U64.from x).val = x.val ∧ 0 ≤ (x.val : Int) ∧ (x.val : Int) < 2 ^ 64 :=
  ⟨by simp,by omega,by have : x.bv.toNat < 2 ^ 64 := x.bv.isLt; change (x.bv.toNat : Int) < _; omega⟩

theorem int32 (a : Std.Array Std.U8 4#usize) :
    (core.convert.num.FromI128I32.from (core.num.I32.from_le_bytes a)).val = extend 32 (Stub.unsigned a.val) ∧
    (core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a)).val = extend 32 (Stub.unsigned a.val) ∧
    -2 ^ 31 ≤ extend 32 (Stub.unsigned a.val) ∧ extend 32 (Stub.unsigned a.val) < 2 ^ 31 := by
  rw [← fromI32]
  exact ⟨by simp,by simp,(core.num.I32.from_le_bytes a).bv.le_toInt,(core.num.I32.from_le_bytes a).bv.toInt_lt⟩

/-- An absolute symbol's value is read in two's complement. -/
theorem int64 (x : Std.U64) : (core.convert.num.FromI128I64.from (UScalar.hcast .I64 x)).val = extend 64 x.val ∧
    -2 ^ 63 ≤ extend 64 x.val ∧ extend 64 x.val < 2 ^ 63 := by
  have e : (UScalar.hcast .I64 x).val = extend 64 x.val := by
    change (x.bv.setWidth 64).toInt = extend 64 x.bv.toNat
    rw [BitVec.setWidth_eq,extend_int]
  rw [← e]
  exact ⟨by simp,(UScalar.hcast .I64 x).bv.le_toInt,(UScalar.hcast .I64 x).bv.toInt_lt⟩

theorem small64 (x : Std.U64) (h : x.val < 2 ^ 63) : (UScalar.hcast .I64 x).val = x.val := by
  change (x.bv.setWidth 64).toInt = x.bv.toNat
  replace h : x.bv.toNat < 2 ^ 63 := h
  rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

theorem nat16 (x : Std.U16) : core.convert.num.FromI128U16.from x = ok (UScalar.hcast .I128 x) ∧
    core.convert.num.FromI64U16.from x = ok (UScalar.hcast .I64 x) ∧
    (UScalar.hcast .I128 x).val = x.val ∧ (UScalar.hcast .I64 x).val = x.val ∧
    0 ≤ (x.val : Int) ∧ (x.val : Int) < 2 ^ 16 := by
  have small : x.bv.toNat < 2 ^ 16 := x.bv.isLt
  refine ⟨rfl,rfl,?_,?_,by omega,by change (x.bv.toNat : Int) < _; omega⟩
  · change (x.bv.setWidth 128).toInt = x.bv.toNat
    rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth]; split_ifs <;> omega
  · change (x.bv.setWidth 64).toInt = x.bv.toNat
    rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth]; split_ifs <;> omega

theorem Stored.is {a b : Slice Std.U8} {p n v w : Nat} (h : Stored a b p n v) (e : v = w) : Stored a b p n w := e ▸ h

/-- The loader's list of fields to move gains `new` if the edit succeeds. -/
def Moved (a b : alloc.vec.Vec (Std.U64 × Std.U16)) (r : core.result.Result Unit Failure) (new : List (Std.U64 × Std.U16)) :
    Prop := b.val = match r with
  | .Ok _ => a.val ++ new
  | .Err _ => a.val

theorem pushed (a : alloc.vec.Vec (Std.U64 × Std.U16)) (x : Std.U64 × Std.U16) (space : a.val.length < Std.Usize.max) :
    ∃ b, alloc.vec.Vec.push a x = ok b ∧ Moved a b (.Ok ()) [x] := by
  obtain ⟨b,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec a x space)
  exact ⟨b,run,is⟩

theorem kept (a : alloc.vec.Vec (Std.U64 × Std.U16)) (e : Failure) (new : List (Std.U64 × Std.U16)) :
    Moved a a (.Err e) new := rfl

theorem unmoved (a : alloc.vec.Vec (Std.U64 × Std.U16)) (r : core.result.Result Unit Failure) : Moved a a r [] := by
  cases r <;> simp [Moved]

end PeField
