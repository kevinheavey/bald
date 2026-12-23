import Lean.Elab.Tactic.Omega
import PeGnuReach
import Straight
import StubBytes
import LeFields

/-! GNU ld's overflow checks on x86 PE relocation fields. The rules are
written over the integers, with no width to wrap in: the extracted check
refuses exactly the fields they refuse, and the fast path writes exactly
the displacement they allow, or nothing. -/

open Aeneas Aeneas.Std Result bald_pe_gnu_reach
set_option linter.unusedSimpArgs false

namespace Gnu.Reach

/-- The values of a signed 32-bit field. -/
def Fits (v : Int) : Prop := -2 ^ 31 ≤ v ∧ v < 2 ^ 31

/-- The values BFD's 32-bit bitfield check admits, read either way. -/
def Spans (v : Int) : Prop := -2 ^ 32 ≤ v ∧ v < 2 ^ 32

instance (v : Int) : Decidable (Fits v) := inferInstanceAs (Decidable (_ ∧ _))
instance (v : Int) : Decidable (Spans v) := inferInstanceAs (Decidable (_ ∧ _))

/-- The target less the image base when it is absolute. -/
def rva (f : Field) : Int := f.target.val - if f.absolute then (f.image_base.val : Int) else 0

/-- i386's DISP32 lives in a 32-bit address space, so the distance wraps
    and only adding the field can overflow. -/
def Disp32 (f : Field) : Prop :=
  f.undefined_weak = false ∧ ¬ Fits ((rva f - f.site_rva.val - 4).bmod (2 ^ 32) + f.addend.val)

/-- A 32-bit address, an absolute one being signed. -/
def Address (f : Field) : Prop :=
  ¬ Spans ((if f.absolute then (f.target.val : Int).bmod (2 ^ 64) else f.target.val + f.image_base.val) + f.addend.val)

/-- A 32-bit RVA: both the target's and the final one must fit, even if
    the addend would cancel the first overflow. -/
def Relative (f : Field) : Prop :=
  f.absolute = true ∧ ¬ (Spans (rva f) ∧ Spans (rva f + f.addend.val))

/-- A displacement from the end of the field and of `rtype - 4` bytes after
    it. GNU lets the plain form to an undefined weak symbol wrap. -/
def Distance (f : Field) : Prop :=
  ¬ (f.rtype.val = 4 ∧ f.undefined_weak = true) ∧ ¬ Fits (rva f - f.site_rva.val - f.rtype.val + f.addend.val)

/-- The fields GNU ld refuses. -/
def Refused (f : Field) : Prop :=
  (f.machine.val = 0x14c ∧ f.rtype.val = 20 ∧ Disp32 f) ∨
  (f.machine.val = 0x8664 ∧
    ((f.rtype.val = 2 ∧ Address f) ∨ (f.rtype.val = 3 ∧ Relative f) ∨
      (4 ≤ f.rtype.val ∧ f.rtype.val ≤ 9 ∧ Distance f)))

instance (f : Field) : Decidable (Refused f) := by
  unfold Refused Disp32 Address Relative Distance
  infer_instance

private theorem plus (x y : Std.I128) (lo : -2 ^ 127 ≤ x.val + y.val) (hi : x.val + y.val < 2 ^ 127) :
    ∃ z, x + y = ok z ∧ Std.I128.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have lo' : IScalar.min .I128 ≤ x.val + y.val := by rw [IScalar.min]; exact lo
  have hi' : x.val + y.val ≤ IScalar.max .I128 := by rw [IScalar.max]; change _ ≤ (2 : Int) ^ 127 - 1; omega
  obtain ⟨z,run,v⟩ := Straight.result (IScalar.add_spec lo' hi')
  have made := Straight.addI x y lo' hi'
  rw [run] at made
  have made : z = ⟨x.bv + y.bv⟩ := by simpa using made
  exact ⟨z,run,made.symm,v⟩

private theorem lit (b : BitVec 16) : (UScalar.mk b : Std.U16).val = b.toNat := rfl

theorem bitfield_exact (v : Std.I128) : bitfield v = ok (decide (Spans v.val)) := by
  have shift : (1#i128 <<< 32#i32 : Result Std.I128) = ok 4294967296#i128 := by
    rw [Straight.sal _ _ (by decide)]; exact congrArg ok (by decide +kernel)
  have wrapped : Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 32#i32) = 4294967296#i128 := by decide +kernel
  have negated : Std.I128.wrapping_neg 4294967296#i128 = (-4294967296)#i128 := by decide +kernel
  have least : ¬ (4294967296#i128 = (-170141183460469231731687303715884105728)#i128) := by decide +kernel
  have short : IScalar.hcast .U32 32#i32 < 128#u32 := by decide +kernel
  have low : ((-4294967296)#i128 : Std.I128).val = -2 ^ 32 := by decide +kernel
  have high : (4294967296#i128 : Std.I128).val = 2 ^ 32 := by decide +kernel
  unfold bitfield
  simp only [shift, wrapped, negated, lift, bind_ok, bind_tc_ok, Straight.holds _ least, Straight.holds _ short]
  simp only [core.ops.range.Range.contains, core.cmp.PartialOrdI128, core.cmp.impls.PartialOrdI128.le,
    core.cmp.impls.PartialOrdI128.lt, IScalar.le_equiv, IScalar.lt_equiv, low, high, Spans, bind_ok, bind_tc_ok]
  by_cases h : -4294967296 ≤ v.val <;> simp [h, core.cmp.impls.PartialOrdI128.lt, IScalar.lt_equiv, high]

theorem checked_exact (m r : Std.U16) (a : Bool) : checked m r a =
    ok (decide ((m.val = 0x14c ∧ r.val = 20) ∨
      (m.val = 0x8664 ∧ (r.val = 2 ∨ (r.val = 3 ∧ a = true) ∨ (4 ≤ r.val ∧ r.val ≤ 9))))) := by
  unfold checked
  split
  · simp [UScalar.eq_equiv, bald_coff_types.IMAGE_REL_I386_REL32, lit]
  · split
    · simp [lit]
    · simp [lit]
    · rename_i three two
      have two : r.val ≠ 2 := fun h => two ((UScalar.eq_equiv _ _).mpr h)
      have three : r.val ≠ 3 := fun h => three ((UScalar.eq_equiv _ _).mpr h)
      by_cases low : 4 ≤ r.val <;> by_cases high : r.val ≤ 9 <;> simp [UScalar.le_equiv, two, three, low, high, lit]
  · rename_i one two
    have one : m.val ≠ 332 := fun h => one ((UScalar.eq_equiv _ _).mpr h)
    have two : m.val ≠ 34404 := fun h => two ((UScalar.eq_equiv _ _).mpr h)
    simp [one, two]

private theorem sum32 (a b : Std.I32) : (Std.I32.checked_add a b).isNone =
    decide (¬ Fits (a.val + b.val)) := by
  change core.option.Option.is_none (core.num.checked_add_IScalar a b) = _
  have h := Std.I32.checked_add_bv_spec a b
  have least : Std.I32.min = -2 ^ 31 := by rw [Std.I32.min_eq]; rfl
  have most : Std.I32.max = 2 ^ 31 - 1 := by rw [Std.I32.max_eq]; rfl
  rw [least, most] at h
  revert h
  cases core.num.checked_add_IScalar a b <;> simp [core.option.Option.is_none, Fits] <;> omega

/-- Narrowing a wide value to a signed word takes its residue. -/
private theorem residue (x : Std.I128) :
    (UScalar.hcast .I32 (IScalar.hcast .U32 x) : Std.I32).val = x.val.bmod (2 ^ 32) := by
  change (BitVec.setWidth 32 (BitVec.signExtend 32 x.bv)).toInt = x.bv.toInt.bmod (2 ^ 32)
  rw [BitVec.setWidth_eq, BitVec.toInt_signExtend]
  rfl

private theorem centered (x : Std.U64) : -2 ^ 63 ≤ (x.val : Int).bmod (2 ^ 64) ∧ (x.val : Int).bmod (2 ^ 64) < 2 ^ 63 := by
  have h : (x.val : Int).bmod (2 ^ 64) = x.bv.toInt := (BitVec.toInt_eq_toNat_bmod x.bv).symm
  rw [h]
  exact ⟨BitVec.le_toInt x.bv, BitVec.toInt_lt (x := x.bv)⟩

private theorem signed (x : Std.U64) :
    (core.convert.num.FromI128I64.from (UScalar.hcast .I64 x)).val = (x.val : Int).bmod (2 ^ 64) := by
  rw [core.convert.num.FromI128I64.from_val_eq]
  exact BitVec.toInt_eq_toNat_bmod x.bv

private theorem narrow (x : Std.I128) :
    (do let r ← core.convert.num.TryFromI32I128.try_from x; core.result.Result.is_err r) =
      ok (decide (¬ Fits x.val)) := by
  unfold core.convert.num.TryFromI32I128.try_from
  by_cases h : Fits x.val
  · rw [dite_eq_left (show -(2:Int) ^ 31 ≤ x.val ∧ x.val < 2 ^ 31 from h)]; simp [core.result.Result.is_err, h]
  · rw [dite_eq_right (show ¬ (-(2:Int) ^ 31 ≤ x.val ∧ x.val < 2 ^ 31) from h)]; simp [core.result.Result.is_err, h]

private theorem as16 (m : Std.U16) (n : Std.U16) (h : m.val = n.val) : m = n := (UScalar.eq_equiv _ _).mpr h

private theorem admitted {f : Field} (two : ¬ f.rtype.val = 2) (three : ¬ f.rtype.val = 3)
    (more : ¬ (4 ≤ f.rtype.val ∧ f.rtype.val ≤ 9)) (i386 : ¬ f.machine.val = 332) : ¬ Refused f := by
  rintro (⟨h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, k, _⟩⟩)
  · exact i386 h
  · exact two h
  · exact three h
  · exact more ⟨h, k⟩

theorem overflows_exact (f : Field) : overflows f = ok (decide (Refused f)) := by
  obtain ⟨m, r, addend, target, absolute, weak, site, base⟩ := f
  have tv := core.convert.num.FromI128U64.from_val_eq target
  have bv := core.convert.num.FromI128U64.from_val_eq base
  have pv := core.convert.num.FromI128U64.from_val_eq site
  have dv := core.convert.num.FromI128I32.from_val_eq addend
  have tn : target.val < 2 ^ 64 := target.hBounds
  have bn : base.val < 2 ^ 64 := base.hBounds
  have pn : site.val < 2 ^ 64 := site.hBounds
  have dn : -2 ^ 31 ≤ addend.val ∧ addend.val < 2 ^ 31 := addend.hBounds
  unfold overflows
  simp only [checked_exact, bind_ok, bind_tc_ok, lift, bald_coff_types.IMAGE_FILE_MACHINE_AMD64,
    bald_coff_types.IMAGE_FILE_MACHINE_I386, bald_coff_types.IMAGE_REL_AMD64_ADDR32,
    bald_coff_types.IMAGE_REL_AMD64_REL32]
  generalize core.convert.num.FromI128U64.from target = t at *
  generalize core.convert.num.FromI128U64.from base = b at *
  generalize core.convert.num.FromI128U64.from site = p at *
  generalize core.convert.num.FromI128I32.from addend = d at *
  have four : (4#i128 : Std.I128).val = 4 := by decide +kernel
  obtain ⟨place, rp, wp, vp⟩ := plus p 4#i128 (by omega) (by omega)
  obtain ⟨far, rf, wf, vf⟩ := Straight.minusI128 t b (by omega) (by omega)
  obtain ⟨full, ru, wu, vu⟩ := plus t b (by omega) (by omega)
  obtain ⟨v, hv, vv⟩ : ∃ v : Std.I128, (if absolute = true then far else t) = v ∧
      v.val = target.val - if absolute then (base.val : Int) else 0 := by
    cases absolute <;> simp [vf, tv, bv]
  have rv : (if absolute = true then ok far else ok t) = ok v := by rw [← hv]; split <;> rfl
  have vn : -2 ^ 64 ≤ v.val ∧ v.val < 2 ^ 64 := by rw [vv]; split <;> omega
  obtain ⟨i, ri, wi, vi⟩ := Straight.minusI128 v place (by omega) (by omega)
  obtain ⟨j, rj, wj, vj⟩ := plus v d (by omega) (by omega)
  simp only [rp, wp, rf, wf, ru, wu, rv, bind_ok, bind_tc_ok, ri, wi, rj, wj]
  have amd : ¬ (332#u16 : Std.U16).val = 34404 := by decide
  by_cases i386 : m.val = 0x14c
  · obtain rfl := as16 m 332#u16 i386
    by_cases kind : r.val = 20
    · have same : i.val = rva ⟨332#u16, r, addend, target, absolute, weak, site, base⟩ - site.val - 4 := by
        simp only [rva]; omega
      cases weak <;> simp [kind, sum32, residue, Refused, Disp32, amd, same]
    · simp [kind, amd, Refused]
  by_cases amd64 : m.val = 0x8664
  · obtain rfl := as16 m 34404#u16 amd64
    by_cases two : r.val = 2
    · obtain rfl := as16 r 2#u16 two
      cases absolute
      · obtain ⟨z, rz, wz, vz⟩ := plus full d (by omega) (by omega)
        simp only [ite_true, ite_false, Bool.false_eq_true, bind_ok, bind_tc_ok, rz, wz, bitfield_exact]
        simp [Refused, Address, vz, vu, tv, bv, dv]
      · have e := signed target
        generalize core.convert.num.FromI128I64.from (UScalar.hcast .I64 target) = a at *
        have an : -2 ^ 63 ≤ a.val ∧ a.val < 2 ^ 63 := by rw [e]; exact centered target
        obtain ⟨z, rz, wz, vz⟩ := plus a d (by clear * - an dn dv; omega) (by clear * - an dn dv; omega)
        simp only [ite_true, ite_false, Bool.false_eq_true, bind_ok, bind_tc_ok, rz, wz, bitfield_exact]
        simp [Refused, Address, vz, e, dv]
    by_cases three : r.val = 3
    · obtain rfl := as16 r 3#u16 three
      have same : v.val = rva ⟨34404#u16, 3#u16, addend, target, absolute, weak, site, base⟩ := vv
      cases absolute
      · simp [Refused, Relative]
      · simp only [bitfield_exact, IScalar.lt_equiv]
        simp [Refused, Relative, ← same, ← dv, ← vj]
        by_cases one : Spans v.val
        · by_cases signs : (v.val < 0 ↔ d.val < 0)
          · simp [one, signs]; rfl
          · have both : Spans j.val := by simp only [Spans] at *; omega
            simp [one, signs, both]; rfl
        · simp [one]; rfl
    by_cases more : 4 ≤ r.val ∧ r.val ≤ 9
    · obtain ⟨extra, re, we, ve⟩ := Straight.minus16 r 4#u16 more.1
      have ev : (UScalar.hcast .I128 extra : Std.I128).val = extra.val := by
        
        rw [UScalar.hcast_val_eq]
        exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
      have fv : (4#u16 : Std.U16).val = 4 := rfl
      obtain ⟨k, rk, wk, vk⟩ := Straight.minusI128 i (UScalar.hcast .I128 extra) (by omega) (by omega)
      obtain ⟨z, rz, wz, vz⟩ := plus k d (by omega) (by omega)
      have same : z.val =
          rva ⟨34404#u16, r, addend, target, absolute, weak, site, base⟩ - site.val - r.val + addend.val := by
        simp only [rva]; omega
      have plain : ¬ r = 2#u16 := fun h => two (by rw [h]; rfl)
      have asked : Refused ⟨34404#u16, r, addend, target, absolute, weak, site, base⟩ ↔
          ¬ (r.val = 4 ∧ weak = true) ∧ ¬ Fits z.val := by
        rw [same]
        simp only [Refused, Distance, two, three, i386, amd64, more, false_and, false_or, true_and, Nat.reduceEqDiff]
      have asked : decide (Refused ⟨34404#u16, r, addend, target, absolute, weak, site, base⟩) =
          decide (¬ (r.val = 4 ∧ weak = true) ∧ ¬ Fits z.val) := decide_eq_decide.mpr asked
      rw [asked]
      have apart : ¬ (34404#u16 : Std.U16) = 332#u16 := by decide
      simp only [apart, more, plain, two, three, i386, amd64, and_self, true_and, false_and, false_or, or_true, decide_true,
        ite_true, ite_false]
      split
      · exact (three rfl).elim
      · have is : (4#uscalar : Std.U16).val = 4 := rfl
        simp only [re, we, core.convert.num.FromI128U16.from, bind_ok, bind_tc_ok, rk, wk, rz, wz, narrow]
        cases weak <;> simp [is, lit]
      · rename_i other
        have other : ¬ r.val = 4 := fun h => other (as16 r 4#u16 h)
        simp only [re, we, core.convert.num.FromI128U16.from, bind_ok, bind_tc_ok, rk, wk, rz, wz, narrow]
        simp [other]
    · simp only [two, three, more, i386, false_and, and_false, or_false, decide_false, Bool.false_eq_true, ite_false]
      exact congrArg ok (decide_eq_false (admitted two three more i386)).symm
  · simp [i386, amd64, Refused]

/-- The displacement `apply_relative` stores: the target plus the field's
    own value, less the site and `rtype` bytes (four for the field, and
    those the relocation type says follow it). -/
def displacement (file : List Std.U8) (at_ rtype target site : Nat) : Int :=
  target + Stub.signed (Stub.field file at_ 4) - site - rtype

/-- What the borrow of four bytes at `k` reads and puts back. -/
private theorem opened (file : Slice Std.U8) (k : Std.Usize) (room : k.val + 4 ≤ file.val.length) :
    ∃ (tail : Slice Std.U8) (b1 : Option (Slice Std.U8) → Slice Std.U8) (a : Std.Array Std.U8 4#usize)
      (b2 : Option (Std.Array Std.U8 4#usize) → Option (Slice Std.U8)),
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) file {start := k} =
        ok (some tail, b1) ∧
      core.option.Option.and_then_mut (core.ops.function.LendingSlice Std.U8 4#usize) (some tail)
        (core.slice.Slice.first_chunk_mut 4#usize) = ok (some a, b2) ∧
      a.val = Stub.field file.val k.val 4 ∧ b1 (b2 (some a)) = file ∧
      ∀ w : Std.Array Std.U8 4#usize, (b1 (b2 (some w))).val = file.val.take k.val ++ w.val ++ file.val.drop (k.val + 4) := by
  have start : k.val ≤ file.length := by simp only [Slice.length]; omega
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have deep : (4#usize : Std.Usize).val ≤ (file.drop k).val.length := by simp [Slice.drop]; omega
  have total : 4 + (file.val.length - (k.val + 4)) = file.val.length - k.val := by omega
  obtain ⟨⟨o, b2⟩, chunk, same, whole, _⟩ :=
    Straight.result (core.slice.Slice.first_chunk_mut.spec 4#usize (file.drop k))
  obtain ⟨a, rfl, av, put⟩ := whole deep
  replace same : b2 (some a) = file.drop k := same
  replace put : ∀ w : Std.Array Std.U8 4#usize, (b2 (some w)).val = w.val ++ (file.drop k).val.drop 4 := put
  have deeper : (file.drop k).val.length = file.val.length - k.val := by simp [Slice.drop]
  obtain ⟨⟨tail, b1⟩, cut⟩ : ∃ r, core.slice.Slice.get_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) file {start := k} = ok r := by
    simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut, start, ite_true]
    exact ⟨_, rfl⟩
  have made := cut
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut, start, ite_true,
    ok.injEq, Prod.mk.injEq] at made
  obtain ⟨rfl, rfl⟩ := made
  refine ⟨file.drop k, _, a, fun w => some (b2 w), cut, ?_, by simpa [Stub.field, Slice.drop] using av, ?_, fun w => ?_⟩
  · simp only [core.option.Option.and_then_mut, core.ops.function.LendingSlice,
      core.ops.function.LendingSlice.call_once, chunk, bind_ok, bind_tc_ok]
  · have size : (b2 (some a)).length = file.length - k.val := by rw [same]; exact deeper
    simp only [size, ↓reduceDIte]
    apply (Slice.eq_iff _ _).mpr
    simp [same, Slice.drop]
  · have size : (b2 (some w)).length = file.length - k.val := by
      simp only [Slice.length, put, List.length_append, List.length_drop, w.property, four, deeper]
      omega
    simp only [size, ↓reduceDIte]
    simp [put, Slice.drop]

private theorem missed (file : Slice Std.U8) (k : Std.Usize) (room : ¬ k.val + 4 ≤ file.val.length) :
    ∃ (o : Option (Slice Std.U8)) (b1 : Option (Slice Std.U8) → Slice Std.U8)
      (b2 : Option (Std.Array Std.U8 4#usize) → Option (Slice Std.U8)),
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) file {start := k} = ok (o, b1) ∧
      core.option.Option.and_then_mut (core.ops.function.LendingSlice Std.U8 4#usize) o
        (core.slice.Slice.first_chunk_mut 4#usize) = ok (none, b2) ∧ b1 (b2 none) = file := by
  by_cases start : k.val ≤ file.length
  · have shallow : ¬ (4#usize : Std.Usize).val ≤ (file.drop k).val.length := by simp [Slice.drop]; omega
    refine ⟨some (file.drop k), _, fun _ => some (file.drop k), by
      simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut, start, ite_true]
      rfl, ?_, ?_⟩
    · simp only [core.option.Option.and_then_mut, core.ops.function.LendingSlice, core.ops.function.LendingSlice.call_once,
        core.slice.Slice.first_chunk_mut, shallow, ↓reduceDIte, bind_ok, bind_tc_ok]
    · apply Slice.eq_iff _ _ |>.mpr
      simp [Slice.drop, Slice.length]
  · refine ⟨none, fun _ => file, fun _ => none, ?_, ?_, rfl⟩
    · simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut, start, ite_false]
    · simp only [core.option.Option.and_then_mut]

/-- The fast path writes the exact displacement at the relocation when the
    addresses are 32-bit, the field lies in the file and the value fits.
    Otherwise it leaves the whole file alone and says so. -/
theorem relative_exact (file : Slice Std.U8) (r : bald_coff_types.Reloc) (target site : Std.U64) :
    apply_relative file r (target, site) ⦃ done out =>
      if (4 ≤ r.rtype.val ∧ r.rtype.val ≤ 9) ∧ (target.val < 2 ^ 32 ∧ site.val < 2 ^ 32) ∧
          r.virtual_address.val + 4 ≤ file.val.length ∧
          Fits (displacement file.val r.virtual_address.val r.rtype.val target.val site.val) then
        done = true ∧ ∃ w : Std.U32,
          out.val = file.val.take r.virtual_address.val ++ (core.num.U32.to_le_bytes w).val ++
            file.val.drop (r.virtual_address.val + 4) ∧
          w.bv.toInt = displacement file.val r.virtual_address.val r.rtype.val target.val site.val
      else done = false ∧ out = file ⦄ := by
  have or_small : (target ||| site).val < 2 ^ 32 ↔ target.val < 2 ^ 32 ∧ site.val < 2 ^ 32 := by
    change (target.bv ||| site.bv).toNat < _ ↔ target.bv.toNat < _ ∧ site.bv.toNat < _
    rw [BitVec.toNat_or]
    exact ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩,
      fun h => Nat.or_lt_two_pow h.1 h.2⟩
  have kinds : core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU16 core.cmp.PartialOrdU16
      core.cmp.PartialOrdU16 ⟨4#u16, 9#u16, false⟩ r.rtype = ok (decide (4 ≤ r.rtype.val ∧ r.rtype.val ≤ 9)) := by
    simp only [core.ops.range.RangeInclusive.contains, core.cmp.PartialOrdU16, core.cmp.impls.PartialOrdU16.le,
      UScalar.le_equiv, bind_ok, bind_tc_ok]
    by_cases h : 4 ≤ r.rtype.val <;> simp [h, core.cmp.impls.PartialOrdU16.le, UScalar.le_equiv]
  have most : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2 ^ 32 - 1 := by decide +kernel
  have at_ : (UScalar.cast .Usize r.virtual_address : Std.Usize).val = r.virtual_address.val := by simp
  unfold apply_relative
  simp only [uncurry, core.ops.range.RangeInclusive.new, bind_ok, bind_tc_ok, lift, bald_coff_types.IMAGE_REL_AMD64_REL32,
    bald_coff_types.IMAGE_REL_AMD64_REL32_5, kinds]
  by_cases kind : 4 ≤ r.rtype.val ∧ r.rtype.val ≤ 9
  swap
  · simp [kind]
  by_cases small : target.val < 2 ^ 32 ∧ site.val < 2 ^ 32
  swap
  · have big : (target ||| site) > core.convert.num.FromU64U32.from core.num.U32.MAX := by
      rw [gt_iff_lt, UScalar.lt_equiv, most]; have := mt or_small.mp small; omega
    simp only [kind, small, and_self, decide_true, ite_true, big, false_and, and_false, ite_false, WP.spec_ok, WP.uncurry']
  have fine : ¬ (target ||| site) > core.convert.num.FromU64U32.from core.num.U32.MAX := by
    rw [gt_iff_lt, UScalar.lt_equiv, most]; have := or_small.mpr small; omega
  simp only [kind, small, and_self, decide_true, ite_true, fine, true_and, ite_false]
  generalize UScalar.cast .Usize r.virtual_address = k at *
  rw [← at_]
  by_cases room : k.val + 4 ≤ file.val.length
  swap
  · obtain ⟨o, b1, b2, r1, r2, same⟩ := missed file k room
    simp [r1, r2, same, room]
  obtain ⟨tail, b1, a, b2, r1, r2, av, same, stored⟩ := opened file k room
  have fv := Stub.offset32 a
  rw [av] at fv
  have fn : -2 ^ 31 ≤ (core.num.I32.from_le_bytes a).val ∧ (core.num.I32.from_le_bytes a).val < 2 ^ 31 :=
    (core.num.I32.from_le_bytes a).hBounds
  have wide : (core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a)).val = _ :=
    core.convert.num.FromI64I32.from_val_eq _
  have tv : (UScalar.hcast .I64 target : Std.I64).val = target.val := by
    rw [UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  have sv : (UScalar.hcast .I64 site : Std.I64).val = site.val := by
    rw [UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  have fv' : (4#i64 : Std.I64).val = 4 := by decide +kernel
  have fk : (4#u16 : Std.U16).val = 4 := rfl
  simp only [r1, r2, uncurry, bind_ok, bind_tc_ok, core.convert.num.FromI64U16.from]
  generalize core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a) = d at *
  generalize UScalar.hcast .I64 target = t at *
  generalize UScalar.hcast .I64 site = p at *
  obtain ⟨extra, re, we, ve⟩ := Straight.minus16 r.rtype 4#u16 kind.1
  have ev : (UScalar.hcast .I64 extra : Std.I64).val = extra.val := by
    rw [UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  generalize hcast_e : (UScalar.hcast .I64 extra : Std.I64) = e at *
  obtain ⟨x, rx, wx, vx⟩ := Straight.minusI64 t p (by omega) (by omega)
  obtain ⟨y, ry, wy, vy⟩ := Straight.minusI64 x 4#i64 (by omega) (by omega)
  obtain ⟨z, rz, wz, vz⟩ := Straight.minusI64 y e (by omega) (by omega)
  obtain ⟨v, rv, wv, vv⟩ := Straight.plusI64 z d (by omega) (by omega)
  have delta : v.val = displacement file.val k.val r.rtype.val target.val site.val := by
    simp only [displacement]; omega
  simp only [rx, wx, ry, wy, re, we, hcast_e, rz, wz, rv, wv, bind_ok, bind_tc_ok,
    core.convert.num.TryFromI32I64.try_from, ← delta, room, true_and]
  by_cases fits : Fits v.val
  · rw [dite_eq_left (show -(2:Int) ^ 31 ≤ v.val ∧ v.val < 2 ^ 31 from fits)]
    simp only [core.result.Result.is_err, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_false, fits, ite_true, WP.spec_ok, WP.uncurry',
      true_and]
    refine ⟨_, stored _, ?_⟩
    change (BitVec.signExtend 32 v.bv).toInt = v.bv.toInt
    rw [BitVec.toInt_signExtend]
    exact Int.bmod_eq_of_le (by have := fits.1; change _ ≤ v.val; norm_num at *; omega)
      (by have := fits.2; change v.val < _; norm_num at *; omega)
  · rw [dite_eq_right (show ¬ (-(2:Int) ^ 31 ≤ v.val ∧ v.val < 2 ^ 31) from fits)]
    simp [core.result.Result.is_err, fits, same]

#print axioms overflows_exact
#print axioms relative_exact
end Gnu.Reach
