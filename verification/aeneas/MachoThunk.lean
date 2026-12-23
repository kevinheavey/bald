import MachoThunks
import MachoWords

/-! Branch thunks. The reference linker has none, so each instruction is
compared with the relocation that would fill it. Addresses have no bound. -/
open Aeneas Aeneas.Std Result bald_macho_thunks
open MachoLink.Reloc (Form pageOf)
open MachoLink.Tables (le)
open MachoBytes (raw splice)
namespace MachoThunk
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-! ### Storing the three words -/

private theorem put32 (out : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ out.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default
        (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k v = ok r ∧
      raw r.val = splice (raw out.val) k.val (le 4 v.val) ∧ r.val.length = out.val.length := by
  have four := LeFields.bytes_length v
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,is,len⟩ := MachoBytes.store out (LeFields.bytes v) k 4#usize four.symm (by omega)
  rw [MachoBytes.raw_le] at is
  refine ⟨r,?_,is,len⟩
  rw [← put]
  simp only [bald_binary_read.endian.ByteOrder.put_at.default,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,core.ops.index.IndexMutSlice,add,wadd,lift,bind_ok,cut,uncurry,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    Array.Insts.CoreConvertAsRefSlice.as_ref]
  exact Straight.pass copy _

private theorem stored (out : Slice Std.U8) (a b c : Std.U32) (size : out.val.length = 12) :
    ∃ r, store out a b c = ok r ∧ raw r.val = [a.val,b.val,c.val].flatMap (le 4) ∧ r.val.length = 12 := by
  obtain ⟨o0,p0,r0,l0⟩ := put32 out 0#usize a (by change 0 + 4 ≤ _; omega)
  obtain ⟨o1,p1,r1,l1⟩ := put32 o0 4#usize b (by change 4 + 4 ≤ _; omega)
  obtain ⟨o2,p2,r2,l2⟩ := put32 o1 8#usize c (by change 8 + 4 ≤ _; omega)
  replace r0 : raw o0.val = splice (raw out.val) 0 (le 4 a.val) := r0
  replace r1 : raw o1.val = splice (raw o0.val) 4 (le 4 b.val) := r1
  replace r2 : raw o2.val = splice (raw o1.val) 8 (le 4 c.val) := r2
  refine ⟨o2,?_,?_,by omega⟩
  · simp only [store,p0,p1,bind_ok]; exact p2
  · rw [r2,r1,r0,MachoBytes.splice_next (Nat.zero_le _) (by simp),MachoBytes.splice_next (Nat.zero_le _) (by simp)]
    simp only [splice,List.take_zero,List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [List.drop_eq_nil_of_le (by simp; omega),List.append_nil]

/-- The code gets its bytes from `store` on an empty array. -/
private theorem filled (a b c : Std.U32) : ∃ r : Std.Array Std.U8 12#usize, (
      let (s, back) := Array.to_slice_mut (Array.repeat 12#usize 0#u8)
      do
      let s1 ← store s a b c
      ok (core.result.Result.Ok (E := EncodingError) (back s1))) = ok (.Ok r) ∧ raw r.val = [a.val,b.val,c.val].flatMap (le 4) := by
  obtain ⟨s,p,is,len⟩ := stored (Array.to_slice (Array.repeat 12#usize 0#u8)) a b c (by rfl)
  refine ⟨Array.from_slice (Array.repeat 12#usize 0#u8) s,?_,?_⟩
  · simp only [Array.to_slice_mut]
    exact Straight.pass p _
  · have same : (Array.from_slice (Array.repeat 12#usize 0#u8) s).val = s.val := by
      simp [Array.from_slice,len]
    rw [same,is]

/-! ### Distances -/

private theorem wide (x : Std.U64) : (core.convert.num.FromI128U64.from x).val = x.val := by
  have small : x.val < 2 ^ 64 := x.bv.isLt
  simp [core.convert.num.FromI128U64.from]
  rw [Int.bmod_eq_emod]
  split_ifs <;> omega

private theorem window (a b d : Std.I128) : core.ops.range.Range.contains core.cmp.PartialOrdI128 core.cmp.PartialOrdI128
      core.cmp.PartialOrdI128 {start := a, «end» := b} d = ok (decide (a.val ≤ d.val ∧ d.val < b.val)) := by
  by_cases l : a.val ≤ d.val <;>
    simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI128.le,core.cmp.impls.PartialOrdI128.lt,
      IScalar.le_equiv,IScalar.lt_equiv,l]

/-- The exact difference of two addresses. -/
private theorem apart (x y : Std.U64) : ∃ d : Std.I128,
    core.convert.num.FromI128U64.from x - core.convert.num.FromI128U64.from y = ok d ∧
      Std.I128.wrapping_sub (core.convert.num.FromI128U64.from x) (core.convert.num.FromI128U64.from y) = d ∧
      d.val = (x.val : Int) - y.val := by
  have a : x.val < 2 ^ 64 := x.bv.isLt
  have b : y.val < 2 ^ 64 := y.bv.isLt
  obtain ⟨d,run,run',is⟩ := Straight.minusI128 (core.convert.num.FromI128U64.from x) (core.convert.num.FromI128U64.from y)
    (by rw [wide,wide]; omega) (by rw [wide,wide]; omega)
  exact ⟨d,run,run',by rw [is,wide,wide]⟩

private theorem limit : REACH = ok 134217728#u64 := by
  unfold REACH; rfl

private theorem reaches_iff (place target : Std.U64) : reaches place target =
    ok (decide (-134217728 ≤ (target.val : Int) - place.val ∧ (target.val : Int) - place.val < 134217728)) := by
  obtain ⟨d,run,run',is⟩ := apart target place
  have c : core.convert.num.FromI128U64.from 134217728#u64 = 134217728#i128 := by decide
  have n : -. 134217728#i128 = ok (-134217728)#i128 := by rfl
  have m : Std.I128.wrapping_neg 134217728#i128 = (-134217728)#i128 := by decide
  have lo : ((-134217728)#i128 : Std.I128).val = -134217728 := by decide
  have hi : (134217728#i128 : Std.I128).val = 134217728 := by decide
  simp only [reaches,lift,bind_ok,run,run',limit,c,n,m,window,lo,hi,is]

private theorem low2 (x : BitVec 64) : x.toNat % 4 = (x.getLsbD 0).toNat + 2 * (x.getLsbD 1).toNat := by
  have a : x.getLsbD 0 = decide (x.toNat / 2 ^ 0 % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have b : x.getLsbD 1 = decide (x.toNat / 2 ^ 1 % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rw [a,b]
  by_cases h : x.toNat / 2 ^ 0 % 2 = 1 <;> by_cases k : x.toNat / 2 ^ 1 % 2 = 1 <;> simp only [h,k,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem whole (x : Std.U64) : x &&& 3#u64 = 0#u64 ↔ x.bv.getLsbD 0 = false ∧ x.bv.getLsbD 1 = false := by
  refine (UScalar.eq_equiv_bv_eq _ _).trans (?_ : x.bv &&& 3#64 = 0#64 ↔ _)
  generalize x.bv = y
  replace y : BitVec 64 := y
  constructor
  · intro h
    have a := congrArg (·.getLsbD 0) h
    have b := congrArg (·.getLsbD 1) h
    simpa using And.intro a b
  · rintro ⟨a,b⟩
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    replace hk : k < 64 := hk
    interval_cases k <;> simp_all

/-- A branch goes straight to its target exactly when the relocation can hold
the distance. -/
theorem direct_iff (place target : Std.U64) (base : Nat) (kind : MachoLink.Reloc.isBranch (BitVec.ofNat 32 base) = true) :
    ∃ b, direct place target = ok b ∧ (b = true ↔ ∃ v, Form.branch.write base place.val target.val = .ok v) := by
  have made : (∃ v, Form.branch.write base place.val target.val = .ok v) ↔
      ((target.val : Int) - place.val) % 4 = 0 ∧ -134217728 ≤ (target.val : Int) - place.val ∧ (target.val : Int) - place.val < 134217728 := by
    constructor
    · rintro ⟨v,h⟩; exact MachoWords.branch_only h
    · rintro ⟨a,b⟩; exact MachoWords.branch_fits kind a b
  have same : (place ^^^ target) &&& 3#u64 = 0#u64 ↔ ((target.val : Int) - place.val) % 4 = 0 := by
    rw [whole]
    change (place.bv ^^^ target.bv).getLsbD 0 = false ∧ (place.bv ^^^ target.bv).getLsbD 1 = false ↔ ((target.bv.toNat : Int) - place.bv.toNat) % 4 = 0
    have a := low2 place.bv
    have b := low2 target.bv
    rw [BitVec.getLsbD_xor,BitVec.getLsbD_xor]
    generalize place.bv.getLsbD 0 = p0 at *
    generalize place.bv.getLsbD 1 = p1 at *
    generalize target.bv.getLsbD 0 = t0 at *
    generalize target.bv.getLsbD 1 = t1 at *
    cases p0 <;> cases p1 <;> cases t0 <;> cases t1 <;> simp at a b ⊢ <;> omega
  simp only [direct,lift,bind_ok,reaches_iff,made]
  by_cases h : (place ^^^ target) &&& 3#u64 = 0#u64
  · exact ⟨_,ite_eq_left h,by rw [decide_eq_true_eq]; exact ⟨fun n => ⟨same.mp h,n⟩,And.right⟩⟩
  · exact ⟨_,ite_eq_right h,by simp [mt same.mpr h]⟩

/-- The words of a thunk, from the relocations that would fill it. -/
def words (at_ target : Int) : CoreLink.Result (List Nat) := do
  CoreLink.require (decide (at_ % 4 = 0) && decide (target % 4 = 0)) "a thunk is not aligned"
  match Form.branch.write 0x14000000 at_ target with
  | .ok near => return [near,0xd4200000,0xd4200000] -- b target; brk #0; brk #0
  | .error _ => -- adrp x16, target@page; add x16, x16, target@pageoff; br x16
    return [← Form.page.write 0x90000010 at_ target,← Form.low.write 0x91000210 (at_ + 4) target,0xd61f0200]

private theorem words_near {at_ target : Int} {v : Nat} (a : at_ % 4 = 0) (b : target % 4 = 0)
    (h : Form.branch.write 0x14000000 at_ target = .ok v) : words at_ target = .ok [v,0xd4200000,0xd4200000] := by
  simp only [words,a,b,decide_true,Bool.and_true,h]; rfl

private theorem words_far {at_ target : Int} {v w : Nat} (a : at_ % 4 = 0) (b : target % 4 = 0)
    (h : ∀ v, Form.branch.write 0x14000000 at_ target ≠ .ok v) (first : Form.page.write 0x90000010 at_ target = .ok v)
    (second : Form.low.write 0x91000210 (at_ + 4) target = .ok w) : words at_ target = .ok [v,w,0xd61f0200] := by
  unfold words
  generalize Form.branch.write 0x14000000 at_ target = x at *
  cases x with
  | ok v => exact absurd rfl (h v)
  | error => simp only [a,b,decide_true,Bool.and_true,first,second]; rfl

private theorem words_error {at_ target : Int}
    (h : ¬ (at_ % 4 = 0 ∧ target % 4 = 0) ∨ ((∀ v, Form.branch.write 0x14000000 at_ target ≠ .ok v) ∧
      ∀ v, Form.page.write 0x90000010 at_ target ≠ .ok v)) : ∃ m, words at_ target = .error m := by
  unfold words
  rw [← Bool.decide_and]
  by_cases a : at_ % 4 = 0 ∧ target % 4 = 0
  · obtain ⟨near,far⟩ := h.resolve_left (not_not.mpr a)
    generalize Form.branch.write 0x14000000 at_ target = x at *
    generalize Form.page.write 0x90000010 at_ target = y at *
    cases x with
    | ok v => exact absurd rfl (near v)
    | error =>
      cases y with
      | ok v => exact absurd rfl (far v)
      | error m => simp only [a,and_self,decide_true]; exact ⟨m,rfl⟩
  · simp only [a,decide_false]; exact ⟨_,rfl⟩

/-- What the Rust does with the words. -/
def Matches (r : core.result.Result (Std.Array Std.U8 12#usize) EncodingError) : CoreLink.Result (List Nat) → Prop
  | .ok words => ∃ bytes, r = .Ok bytes ∧ raw bytes.val = words.flatMap (le 4)
  | .error _ => ∃ e, r = .Err e

private theorem patch_field (base : Std.U32) (offset : Std.I64) :
    ∃ r, bald_aarch64_encoding.patch_adr base offset = ok r ∧
      (r.bv.extractLsb' 5 19 ++ r.bv.extractLsb' 29 2 : BitVec 21) = offset.bv.setWidth 21 ∧
      r.bv &&& 0x9f00001f#32 = base.bv &&& 0x9f00001f#32 := by
  refine ⟨_,by straight [bald_aarch64_encoding.patch_adr],?_,?_⟩
  · bitwise using base
  · bitwise using base

private theorem aligned_iff (x y : Std.U64) :
    ((x ||| y) &&& 3#u64 != 0#u64) = !(decide ((x.val : Int) % 4 = 0) && decide ((y.val : Int) % 4 = 0)) := by
  have same : (x ||| y) &&& 3#u64 = 0#u64 ↔ (x.val : Int) % 4 = 0 ∧ (y.val : Int) % 4 = 0 := by
    rw [whole]
    change (x.bv ||| y.bv).getLsbD 0 = false ∧ (x.bv ||| y.bv).getLsbD 1 = false ↔ ((x.bv.toNat : Int)) % 4 = 0 ∧ (y.bv.toNat : Int) % 4 = 0
    have a := low2 x.bv
    have b := low2 y.bv
    rw [BitVec.getLsbD_or,BitVec.getLsbD_or]
    generalize x.bv.getLsbD 0 = p0 at *
    generalize x.bv.getLsbD 1 = p1 at *
    generalize y.bv.getLsbD 0 = t0 at *
    generalize y.bv.getLsbD 1 = t1 at *
    cases p0 <;> cases p1 <;> cases t0 <;> cases t1 <;> simp at a b ⊢ <;> omega
  by_cases h : (x ||| y) &&& 3#u64 = 0#u64
  · have := same.mp h
    simp only [h,bne_self_eq_false,this,decide_true,Bool.and_true,Bool.not_true]
  · rw [bne_iff_ne.mpr h,← Bool.decide_and]
    simp only [mt same.mpr h,decide_false,Bool.not_false]

/-- A page's address, and the distance in pages that `encode` finds. -/
private theorem paged (x : Std.U64) : ((x &&& ~~~4095#u64).val : Int) = pageOf x.val := by
  have e : (x &&& ~~~4095#u64).bv = (x.bv >>> 12) <<< 12 := by
    change x.bv &&& ~~~4095#64 = _
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    replace hk : k < 64 := hk
    interval_cases k <;> simp
  change (((x &&& ~~~4095#u64).bv.toNat : Nat) : Int) = _
  rw [e]
  have small : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  change (((x.bv >>> 12 <<< 12 : BitVec 64).toNat : Nat) : Int) = pageOf (x.bv.toNat : Nat)
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,pageOf]
  omega

private theorem pages (x y : Std.U64) : ∃ d p : Std.I128,
    core.convert.num.FromI128U64.from (x &&& ~~~4095#u64) - core.convert.num.FromI128U64.from (y &&& ~~~4095#u64) = ok d ∧
      Std.I128.wrapping_sub (core.convert.num.FromI128U64.from (x &&& ~~~4095#u64))
        (core.convert.num.FromI128U64.from (y &&& ~~~4095#u64)) = d ∧
      d >>> 12#i32 = ok p ∧ Std.I128.wrapping_shr d (IScalar.hcast .U32 12#i32) = p ∧
      p.val = (pageOf x.val - pageOf y.val) / 4096 := by
  obtain ⟨d,run,run',is⟩ := apart (x &&& ~~~4095#u64) (y &&& ~~~4095#u64)
  rw [paged,paged] at is
  refine ⟨d,⟨d.bv.sshiftRight 12⟩,run,run',Straight.sar _ _ (by decide),?_,?_⟩
  · exact (IScalar.eq_equiv_bv_eq _ _).mpr (congrArg d.bv.sshiftRight (by decide))
  · rw [← is]
    change (d.bv.sshiftRight 12).toInt = d.bv.toInt / 4096
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl

private theorem narrow (x : BitVec 128) : BitVec.ofInt 21 x.toInt = x.setWidth 21 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt,BitVec.toNat_setWidth,BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

private theorem shifts (x : BitVec 64) :
    (x >>> 2).setWidth 32 &&& 0x3ffffff#32 = (x.sshiftRight 2).setWidth 32 &&& 0x3ffffff#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  interval_cases k <;> simp [BitVec.getElem_sshiftRight]

/-- A thunk holds what the relocations store, and is refused when they would be. -/
theorem thunk (at_ target : Std.U64) : ∃ r, encode at_ target = ok r ∧ Matches r (words at_.val target.val) := by
  have odd := aligned_iff at_ target
  by_cases even : (at_.val : Int) % 4 = 0 ∧ (target.val : Int) % 4 = 0
  case neg =>
    rw [← Bool.decide_and,decide_eq_false even] at odd
    obtain ⟨m,bad⟩ := words_error (.inl even)
    rw [bad]
    exact ⟨.Err .Alignment,by simp only [encode,lift,bind_ok,odd,Bool.not_false,ite_true],_,rfl⟩
  simp only [even.1,even.2,decide_true,Bool.and_true,Bool.not_true] at odd
  by_cases near : -134217728 ≤ (target.val : Int) - at_.val ∧ (target.val : Int) - at_.val < 134217728
  · -- One branch.
    obtain ⟨w,e⟩ : ∃ w : Std.U32, w = ⟨0x14000000#32 ||| ((((target.bv - at_.bv) >>> 2 : BitVec 64).setWidth 32) &&& 0x3ffffff#32)⟩ := ⟨_,rfl⟩
    obtain ⟨bytes,run,is⟩ := filled w 0xd4200000#u32 0xd4200000#u32
    have exact_ : (target.bv - at_.bv : BitVec 64).toInt = (target.val : Int) - at_.val := by
      have a : target.bv.toNat < 2 ^ 64 := target.bv.isLt
      have b : at_.bv.toNat < 2 ^ 64 := at_.bv.isLt
      change -134217728 ≤ (target.bv.toNat : Int) - at_.bv.toNat ∧ (target.bv.toNat : Int) - at_.bv.toNat < 134217728 at near
      change _ = (target.bv.toNat : Int) - at_.bv.toNat
      have d : (target.bv - at_.bv : BitVec 64).toNat = (2 ^ 64 - at_.bv.toNat + target.bv.toNat) % 2 ^ 64 := BitVec.toNat_sub _ _
      rw [BitVec.toInt_eq_toNat_cond,d]
      split_ifs <;> omega
    have first : Form.branch.write 0x14000000 at_.val target.val = .ok w.val :=
      MachoWords.branch (word := w.bv) (by omega) near (by rw [e]; change _ ||| _ = _; rw [shifts,MachoWords.branch_field,exact_])
    refine ⟨.Ok bytes,?_,?_⟩
    · have yes : reaches at_ target = ok true := by rw [reaches_iff,decide_eq_true near]
      rw [e] at run
      straight [encode,odd,yes]
      exact run
    · rw [words_near even.1 even.2 first]
      exact ⟨bytes,rfl,is⟩
  -- An address in x16.
  have no : reaches at_ target = ok false := by rw [reaches_iff,decide_eq_false near]
  have none_ : ∀ v, Form.branch.write 0x14000000 at_.val target.val ≠ .ok v := fun v h => near (MachoWords.branch_only h).2
  obtain ⟨d,p,s0,s0',s1,s1',is⟩ := pages target at_
  have shifted : (⟨d.bv.sshiftRight (Std.I32.toNat 12#i32)⟩ : Std.I128) = p := by
    rw [Straight.sar _ _ (by decide)] at s1; simpa using s1
  have l : Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 20#i32) = 1048576#i128 := by decide
  have k : 1#i128 <<< 20#i32 = ok 1048576#i128 := by rw [Straight.sal _ _ (by decide)]; rfl
  have n : -. 1048576#i128 = ok (-1048576)#i128 := by rfl
  have m : Std.I128.wrapping_neg 1048576#i128 = (-1048576)#i128 := by decide
  have lo : ((-1048576)#i128 : Std.I128).val = -1048576 := by decide
  have hi : (1048576#i128 : Std.I128).val = 1048576 := by decide
  have ne : ¬ (1048576#i128 : Std.I128) = (-170141183460469231731687303715884105728)#i128 := by decide
  by_cases close : -1048576 ≤ (pageOf target.val - pageOf at_.val) / 4096 ∧ (pageOf target.val - pageOf at_.val) / 4096 < 1048576
  case neg =>
    obtain ⟨m',bad⟩ := words_error (.inr ⟨none_,fun v h => close (MachoWords.page_only h)⟩)
    rw [bad]
    refine ⟨.Err .Range,?_,_,rfl⟩
    straight [encode,odd,no,s0,s0',s1,s1',l,k,n,m,ne]
    simp (disch := decide) only [Straight.holds,bind_ok,shifted,window,lo,hi,is,close,decide_false,Bool.false_eq_true,ite_false]
  obtain ⟨w,patch,field,kept⟩ := patch_field 0x90000010#u32 (IScalar.cast .I64 p)
  obtain ⟨x,e⟩ : ∃ x : Std.U32, x = ⟨0x91000210#32 ||| ((target.bv &&& 4095#64).setWidth 32 <<< 10)⟩ := ⟨_,rfl⟩
  obtain ⟨bytes,run,made⟩ := filled w x 0xd61f0200#u32
  have first : Form.page.write 0x90000010 at_.val target.val = .ok w.val := by
    refine MachoWords.page (base := 0x90000010#32) (word := w.bv) (by decide) kept ?_ close
    rw [field,← is]
    change (p.bv.signExtend 64).setWidth 21 = BitVec.ofInt 21 p.bv.toInt
    rw [narrow]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp [BitVec.getElem_signExtend]
  have second : Form.low.write 0x91000210 (at_.val + 4) target.val = .ok x.val := by
    refine MachoWords.low (base := 0x91000210#32) (word := x.bv) 0 (by decide) (by simp) ?_
    have value : BitVec.ofInt 12 ((target.val : Int) % 4096 / (2 ^ 0 : Nat)) = target.bv.setWidth 12 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt,BitVec.toNat_setWidth]
      change (((target.bv.toNat : Int) % 4096 / 1) % 4096).toNat = _
      omega
    rw [value,e]
    change 0x91000210#32 ||| ((target.bv &&& 4095#64).setWidth 32 <<< 10) = _
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [MachoLink.Reloc.insert_get _ _ _ _ hj]
    interval_cases j <;> simp
  refine ⟨.Ok bytes,?_,?_⟩
  · rw [e] at run
    straight [encode,odd,no,s0,s0',s1,s1',l,k,n,m,ne]
    simp (disch := decide) only [Straight.holds,bind_ok,shifted,window,lo,hi,is,close,and_self,decide_true,ite_true]
    refine (Straight.pass patch _).trans ?_
    exact run
  · rw [words_far even.1 even.2 none_ first second]
    exact ⟨bytes,rfl,made⟩

#print axioms direct_iff
#print axioms thunk
end MachoThunk
