import LeFields
import MachoStubs

/-! Mach-O stubs reach their pointer slots from any 64-bit address, at any
offset of any output buffer with room for the stub. Addresses wrap. -/
open Aeneas Aeneas.Std Result bald_macho_stubs
open LeFields (word set)
namespace MachoStubReach
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- The start of the 4 KiB page holding an address. -/
def page (x : Std.U64) : Nat := x.val / 4096 * 4096

/-- The 21-bit immediate of an ADRP instruction. -/
def adrField (w : BitVec 32) : BitVec 21 := w.extractLsb' 5 19 ++ w.extractLsb' 29 2

/-- Pages from one address to the next, as a signed 64-bit difference. -/
def distance (pc target : Std.U64) : Std.I64 :=
  ⟨((target.bv &&& 0xfffffffffffff000#64) - (pc.bv &&& 0xfffffffffffff000#64)).sshiftRight 12⟩

private theorem page_bits (x : Std.U64) : (x.bv &&& 0xfffffffffffff000#64).toNat = page x := by
  have h : x.bv &&& 0xfffffffffffff000#64 = (x.bv >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    interval_cases k <;> simp
  have small : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  rw [h,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  change x.bv.toNat / 4096 * 4096 % 2 ^ 64 = x.bv.toNat / 4096 * 4096
  omega

theorem distance_value (pc target : Std.U64) :
    ((page pc : Int) + 4096 * (distance pc target).val) % 2 ^ 64 = page target := by
  have small : page target < 2 ^ 64 := by rw [← page_bits]; exact BitVec.isLt _
  have small' : page pc < 2 ^ 64 := by rw [← page_bits]; exact BitVec.isLt _
  have mt : page target % 4096 = 0 := by unfold page; omega
  have mp : page pc % 4096 = 0 := by unfold page; omega
  have sub : ((target.bv &&& 0xfffffffffffff000#64) - (pc.bv &&& 0xfffffffffffff000#64) : BitVec 64).toNat =
      (2 ^ 64 - page pc + page target) % 2 ^ 64 := by rw [BitVec.toNat_sub,page_bits,page_bits]
  have value : (distance pc target).val = ((target.bv &&& 0xfffffffffffff000#64) -
      (pc.bv &&& 0xfffffffffffff000#64) : BitVec 64).toInt / 4096 := by
    change (BitVec.sshiftRight _ 12).toInt = _
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]
    rfl
  rw [value,BitVec.toInt_eq_toNat_cond,sub]
  split_ifs <;> omega

theorem start (stub : Std.U64) : Pc.at stub 0#u64 = ok stub := by
  simp only [Pc.at,core.num.wrapping.WrappingU64.add,core.num.wrapping.add,bind_ok]
  congr 1
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (by change stub.bv + 0#64 = stub.bv; simp)

theorem pages_run (pc target : Std.U64) : Pc.pages pc target = ok (distance pc target) := by
  straight [Pc.pages,core.num.wrapping.WrappingU64.bitand,core.num.wrapping.WrappingU64.sub,
    core.num.wrapping.bitand,core.num.wrapping.sub]

theorem patch_adr_field (base : Std.U32) (offset : Std.I64) :
    ∃ r, bald_aarch64_encoding.patch_adr base offset = ok r ∧ adrField r.bv = offset.bv.setWidth 21 ∧
      r.bv &&& 0x9f00001f#32 = base.bv &&& 0x9f00001f#32 := by
  refine ⟨_,by straight [bald_aarch64_encoding.patch_adr],?_,?_⟩
  · bitwise [adrField] using base
  · bitwise using base

/-- An ADRP immediate can hold the page distance. -/
def near (pc target : Std.U64) : Prop :=
  -1048576 ≤ (distance pc target).val ∧ (distance pc target).val < 1048576

instance (pc target : Std.U64) : Decidable (near pc target) := inferInstanceAs (Decidable (_ ∧ _))

theorem window (pc target : Std.U64) (a b : Std.I64) (low : a.val = -1048576) (high : b.val = 1048576) :
    core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
      {start := a, «end» := b} (distance pc target) = ok (decide (near pc target)) := by
  by_cases l : -1048576 ≤ (distance pc target).val <;>
    simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI64.le,core.cmp.impls.PartialOrdI64.lt,
      near,IScalar.le_equiv,IScalar.lt_equiv,low,high,l]

/-- ADRP at `pc` computes the page of `target`. -/
def adrpTo (w : Nat) (reg : Nat) (pc target : Std.U64) : Prop :=
  BitVec.ofNat 32 w &&& 0x9f00001f#32 = 0x90000000#32 ||| BitVec.ofNat 32 reg ∧
  (near pc target →
    ((page pc : Int) + 4096 * (adrField (BitVec.ofNat 32 w)).toInt) % 2 ^ 64 = page target)

private theorem field_value (x : Std.I64) (low : -1048576 ≤ x.val) (high : x.val < 1048576) :
    (x.bv.setWidth 21).toInt = x.val := by
  have e : x.val = x.bv.toInt := rfl
  have small : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  rw [e] at low high ⊢
  rw [BitVec.toInt_eq_toNat_cond] at low high ⊢
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth]
  split_ifs at * <;> omega

theorem adrp (base : Std.U32) (reg : Nat) (pc target : Std.U64)
    (is : base.bv &&& 0x9f00001f#32 = 0x90000000#32 ||| BitVec.ofNat 32 reg) :
    ∃ r, bald_aarch64_encoding.patch_adr base (distance pc target) = ok r ∧ adrpTo r.val reg pc target := by
  obtain ⟨r,run,field,kept⟩ := patch_adr_field base (distance pc target)
  have back : BitVec.ofNat 32 r.val = r.bv := by change BitVec.ofNat 32 r.bv.toNat = _; simp
  refine ⟨r,run,by rw [back,kept,is],fun close => ?_⟩
  rw [back,field,field_value _ close.1 close.2]
  exact distance_value pc target

/-- LDR (64-bit, unsigned offset) of the low 12 bits of an aligned address. -/
def ldrTo (w : Nat) (base : BitVec 32) (target : Std.U64) : Prop :=
  BitVec.ofNat 32 w &&& 0xffc003ff#32 = base ∧
  ((BitVec.ofNat 32 w).extractLsb' 10 12).toNat * 8 = target.val % 4096

theorem ldr (r : Std.U32) (base : BitVec 32) (target : Std.U64) (aligned : target.val % 8 = 0)
    (kept : r.bv &&& 0xffc003ff#32 = base)
    (field : r.bv.extractLsb' 10 12 = (target.bv.extractLsb' 3 9).setWidth 12) : ldrTo r.val base target := by
  have back : BitVec.ofNat 32 r.val = r.bv := by change BitVec.ofNat 32 r.bv.toNat = _; simp
  refine ⟨by rw [back,kept],?_⟩
  rw [back,field,BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  change target.val / 2 ^ 3 % 2 ^ 9 % 2 ^ 12 * 8 = _
  omega

theorem put_at (out : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ out.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default
        (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k v = ok r ∧ r.val = set out.val k.val v := by
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,is⟩ := LeFields.put out k v room
  refine ⟨r,?_,is⟩
  rw [← put]
  simp only [bald_binary_read.endian.ByteOrder.put_at.default,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,core.ops.index.IndexMutSlice,add,wadd,lift,bind_ok,cut,uncurry,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    Array.Insts.CoreConvertAsRefSlice.as_ref]
  exact Straight.pass copy _

/-- Look up a word or byte through the writes. -/
macro "fields" : tactic => `(tactic| simp (disch := (try simp only [LeFields.set_length]) <;> omega) only
  [LeFields.word_self,LeFields.word_other,LeFields.set_other])

/-- Every byte outside the stub is untouched. -/
def Outside (before after : List Std.U8) (field size : Nat) : Prop :=
  after.length = before.length ∧ ∀ i, i < field ∨ field + size ≤ i → after[i]? = before[i]?

/-- ADRP, LDR and BR reach the slot, and the stub is refused only when the
slot's page is out of ADRP range. -/
theorem arm64 (out : Slice Std.U8) (field : Std.Usize) (stub slot : Std.U64)
    (room : field.val + 12 ≤ out.val.length) (aligned : slot.val % 8 = 0) :
    ∃ r after, encode_stub out .Arm64 field stub slot = ok (r,after) ∧
      (r = .Ok () ↔ near stub slot) ∧ (r ≠ .Ok () → after = out) ∧
      (r = .Ok () → adrpTo (word after.val field.val) 16 stub slot ∧
        ldrTo (word after.val (field.val + 4)) 0xf9400210#32 slot ∧
        word after.val (field.val + 8) = 0xd61f0200 ∧ Outside out.val after.val field.val 12) := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  obtain ⟨n4,a4,w4,is4⟩ := Straight.plusSize field 4#usize (by change field.val + 4 ≤ _; omega)
  obtain ⟨n8,a8,w8,is8⟩ := Straight.plusSize field 8#usize (by change field.val + 8 ≤ _; omega)
  replace is4 : n4.val = field.val + 4 := is4
  replace is8 : n8.val = field.val + 8 := is8
  have start := start stub
  obtain ⟨w0,adr,first⟩ := adrp 2415919120#u32 16 stub slot (by decide)
  obtain ⟨o1,p1,e1⟩ := put_at out field w0 (by omega)
  let w1 : Std.U32 := 4181721616#u32 |||
    ⟨((slot.bv &&& 4095#64) >>> 3).setWidth 32 <<< 10⟩
  obtain ⟨o2,p2,e2⟩ := put_at o1 n4 w1 (by rw [e1,LeFields.set_length]; omega)
  obtain ⟨o3,p3,e3⟩ := put_at o2 n8 3592356352#u32 (by rw [e2,e1,LeFields.set_length,LeFields.set_length]; omega)
  rw [is4] at e2
  rw [is8] at e3
  by_cases close : near stub slot
  · refine ⟨.Ok (),o3,?_,by simp [close],by simp,fun _ => ⟨?_,?_,?_,?_⟩⟩
    · straight [encode_stub,start,pages_run,a4,w4,a8,w8]
      simp (disch := decide) only [Straight.holds,window,close,decide_true,ite_true,bind_ok,adr,p1]
      exact (Straight.pass p2 _).trans (Straight.pass p3 _)
    · rw [e3,e2,e1]; fields; exact first
    · rw [e3,e2,e1]; fields
      refine ldr w1 _ slot aligned ?_ ?_
      · change (4181721616#32 ||| ((slot.bv &&& 4095#64) >>> 3).setWidth 32 <<< 10) &&& 4290774015#32 = _
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        interval_cases k <;> simp
      · change (4181721616#32 ||| ((slot.bv &&& 4095#64) >>> 3).setWidth 32 <<< 10).extractLsb' 10 12 = _
        bitwise using slot
    · rw [e3,e2,e1]; fields; rfl
    · rw [e3,e2,e1]
      refine ⟨by simp only [LeFields.set_length],fun i away => ?_⟩
      fields
  · refine ⟨.Err .DoesNotFit,out,?_,by simp [close],by simp,by simp⟩
    straight [encode_stub,start,pages_run,a4,w4,a8,w8]
    simp (disch := decide) only [Straight.holds,window,close,decide_false,Bool.false_eq_true,ite_false,bind_ok]

/-- The signed distance to a target, as the processor adds it. -/
theorem displaced (stub target bias : Std.U64) :
    ∃ pc : Std.U64, ∃ d : Std.I64, Pc.at stub bias = ok pc ∧ Pc.displacement pc target = ok d ∧
      d.bv = target.bv - (stub.bv + bias.bv) ∧ ((stub.val : Int) + bias.val + d.val) % 2 ^ 64 = target.val := by
  refine ⟨⟨stub.bv + bias.bv⟩,UScalar.hcast .I64 (⟨target.bv - (stub.bv + bias.bv)⟩ : Std.U64),
    by straight [Pc.at,core.num.wrapping.WrappingU64.add,core.num.wrapping.add],
    by straight [Pc.displacement,core.num.wrapping.WrappingU64.sub,core.num.wrapping.sub],?_,?_⟩
  · change (target.bv - (stub.bv + bias.bv) : BitVec 64).setWidth 64 = _; simp
  have a : target.bv.toNat < 2 ^ 64 := target.bv.isLt
  have b : stub.bv.toNat < 2 ^ 64 := stub.bv.isLt
  have c : bias.bv.toNat < 2 ^ 64 := bias.bv.isLt
  change ((stub.bv.toNat : Int) + bias.bv.toNat + ((target.bv - (stub.bv + bias.bv) : BitVec 64).setWidth 64).toInt) %
    2 ^ 64 = target.bv.toNat
  rw [BitVec.setWidth_eq]
  have e : (target.bv - (stub.bv + bias.bv) : BitVec 64).toNat =
      (2 ^ 64 - (stub.bv.toNat + bias.bv.toNat) % 2 ^ 64 + target.bv.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub,BitVec.toNat_add]
  rw [BitVec.toInt_eq_toNat_cond,e]
  split_ifs <;> omega

/-- The two's complement value of a field. -/
def signed (w : Nat) : Int := if w < 2147483648 then w else w - 4294967296

theorem field_signed (v : Std.I32) : signed (IScalar.hcast .U32 v).val = v.val := by
  have small : v.bv.toNat < 2 ^ 32 := v.bv.isLt
  change signed (v.bv.signExtend 32).toNat = v.bv.toInt
  rw [BitVec.signExtend_eq,signed,BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

/-- `jmpq *rel(%rip)` counts from the end of its six bytes. The stub is refused
only when no 32-bit displacement reaches the slot. -/
theorem x86_64 (out : Slice Std.U8) (field : Std.Usize) (stub slot : Std.U64)
    (room : field.val + 6 ≤ out.val.length) :
    ∃ r after d, encode_stub out .X86_64 field stub slot = ok (r,after) ∧
      ((stub.val : Int) + 6 + d) % 2 ^ 64 = slot.val ∧ -2 ^ 63 ≤ d ∧ d < 2 ^ 63 ∧
      (r = .Ok () ↔ -2147483648 ≤ d ∧ d < 2147483648) ∧
      after.val[field.val]? = some 255#u8 ∧ after.val[field.val + 1]? = some 37#u8 ∧
      (r = .Ok () → signed (word after.val (field.val + 2)) = d) ∧ Outside out.val after.val field.val 6 := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  obtain ⟨n1,a1,w1,is1⟩ := Straight.plusSize field 1#usize (by change field.val + 1 ≤ _; omega)
  obtain ⟨n2,a2,w2,is2⟩ := Straight.plusSize field 2#usize (by change field.val + 2 ≤ _; omega)
  replace is1 : n1.val = field.val + 1 := is1
  replace is2 : n2.val = field.val + 2 := is2
  obtain ⟨pc,d,at6,away,_,adds⟩ := displaced stub slot 6#u64
  obtain ⟨o1,p1,e1⟩ := Straight.result (Slice.update_spec out field 255#u8 (by change field.val < out.val.length; omega))
  have v1 : o1.val = out.val.set field.val 255#u8 := by rw [e1]; simp
  obtain ⟨⟨x,back⟩,p2,_,b⟩ := Straight.result (Slice.index_mut_usize_spec o1 n1 (by
    change n1.val < o1.val.length; rw [v1,List.length_set]; omega))
  have v2 : (back 37#u8).val = (out.val.set field.val 255#u8).set (field.val + 1) 37#u8 := by
    rw [b,← v1,← is1]; simp
  have len : (back 37#u8).val.length = out.val.length := by rw [v2]; simp
  have low0 : ((out.val.set field.val 255#u8).set (field.val + 1) 37#u8)[field.val]? = some 255#u8 := by
    rw [List.getElem?_set_ne (by omega),List.getElem?_set_self (by omega)]
  have low1 : ((out.val.set field.val 255#u8).set (field.val + 1) 37#u8)[field.val + 1]? = some 37#u8 := by
    rw [List.getElem?_set_self (by simp; omega)]
  have rest : ∀ i, i < field.val ∨ field.val + 2 ≤ i →
      ((out.val.set field.val 255#u8).set (field.val + 1) 37#u8)[i]? = out.val[i]? := by
    intro i outside
    rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega)]
  have low : -2 ^ 63 ≤ d.val := by scalar_tac
  have high : d.val < 2 ^ 63 := by scalar_tac
  by_cases fits : -2147483648 ≤ d.val ∧ d.val < 2147483648
  · let v : Std.I32 := .ofIntCore d.val fits
    have vv : v.val = d.val := IScalar.ofInt_val_eq _
    obtain ⟨o3,p3,e3⟩ := put_at (back 37#u8) n2 (IScalar.hcast .U32 v) (by omega)
    rw [is2,v2] at e3
    refine ⟨.Ok (),o3,d.val,?_,adds,low,high,by simp [fits],?_,?_,fun _ => ?_,?_,fun i outside => ?_⟩
    · have conv : core.convert.num.TryFromI32I64.try_from d = ok (.Ok v) := dite_eq_left fits
      straight [encode_stub,p1,a1,w1,p2,uncurry,at6,away,conv,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,a2,w2]
      exact Straight.pass p3 _
    · rw [e3,LeFields.set_other _ _ _ _ (by simp; omega) (by omega)]; exact low0
    · rw [e3,LeFields.set_other _ _ _ _ (by simp; omega) (by omega)]; exact low1
    · rw [e3,LeFields.word_self _ _ _ (by simp; omega),field_signed v,vv]
    · rw [e3,LeFields.set_length]; simp
    · rw [e3,LeFields.set_other _ _ _ _ (by simp; omega) (by omega)]; exact rest i (by omega)
  · refine ⟨.Err .DoesNotFit,back 37#u8,d.val,?_,adds,low,high,by simp; omega,?_,?_,by simp,len,fun i outside => ?_⟩
    · have conv : core.convert.num.TryFromI32I64.try_from d = ok (.Err ()) := dite_eq_right fits
      straight [encode_stub,p1,a1,w1,p2,uncurry,at6,away,conv,core.result.Result.map_err,
        encode_stub.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFailure,encode_stub.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFailure.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok]
    · rw [v2]; exact low0
    · rw [v2]; exact low1
    · rw [v2]; exact rest i (by omega)


/-- The word after the three instructions, added to pc, gives the low half of
the slot's address. Mach-O has no 64-bit ARM pointers here. -/
theorem arm (out : Slice Std.U8) (field : Std.Usize) (stub slot : Std.U64)
    (room : field.val + 16 ≤ out.val.length) :
    ∃ after, encode_stub out .Arm field stub slot = ok (.Ok (),after) ∧
      word after.val field.val = 0xe59fc004 ∧ word after.val (field.val + 4) = 0xe08fc00c ∧
      word after.val (field.val + 8) = 0xe59cf000 ∧
      (stub.val + 12 + word after.val (field.val + 12)) % 2 ^ 32 = slot.val % 2 ^ 32 ∧
      Outside out.val after.val field.val 16 := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  obtain ⟨n4,a4,w4,is4⟩ := Straight.plusSize field 4#usize (by change field.val + 4 ≤ _; omega)
  obtain ⟨n8,a8,w8,is8⟩ := Straight.plusSize field 8#usize (by change field.val + 8 ≤ _; omega)
  obtain ⟨n12,a12,w12,is12⟩ := Straight.plusSize field 12#usize (by change field.val + 12 ≤ _; omega)
  replace is4 : n4.val = field.val + 4 := is4
  replace is8 : n8.val = field.val + 8 := is8
  replace is12 : n12.val = field.val + 12 := is12
  obtain ⟨pc,d,at12,away,bits,_⟩ := displaced stub slot 12#u64
  obtain ⟨o1,p1,e1⟩ := put_at out field 0xe59fc004#u32 (by omega)
  obtain ⟨o2,p2,e2⟩ := put_at o1 n4 0xe08fc00c#u32 (by rw [e1]; simp only [LeFields.set_length]; omega)
  obtain ⟨o3,p3,e3⟩ := put_at o2 n8 0xe59cf000#u32 (by rw [e2,e1]; simp only [LeFields.set_length]; omega)
  obtain ⟨o4,p4,e4⟩ := put_at o3 n12 (IScalar.hcast .U32 d) (by
    rw [e3,e2,e1]; simp only [LeFields.set_length]; omega)
  rw [is4] at e2; rw [is8] at e3; rw [is12] at e4
  refine ⟨o4,?_,?_,?_,?_,?_,?_⟩
  · straight [encode_stub,p1,a4,w4,p2,a8,w8,p3,a12,w12,at12,away,p4]
  · rw [e4,e3,e2,e1]; fields; rfl
  · rw [e4,e3,e2,e1]; fields; rfl
  · rw [e4,e3,e2,e1]; fields; rfl
  · rw [e4,e3,e2,e1]; fields
    have a : slot.bv.toNat < 2 ^ 64 := slot.bv.isLt
    have b : stub.bv.toNat < 2 ^ 64 := stub.bv.isLt
    change (stub.bv.toNat + 12 + (d.bv.signExtend 32).toNat) % 2 ^ 32 = slot.bv.toNat % 2 ^ 32
    rw [BitVec.signExtend_eq_setWidth_of_le _ (by decide),BitVec.toNat_setWidth,bits,BitVec.toNat_sub,BitVec.toNat_add]
    change (stub.bv.toNat + 12 + (2 ^ 64 - (stub.bv.toNat + 12) % 2 ^ 64 + slot.bv.toNat) % 2 ^ 64 % 2 ^ 32) % 2 ^ 32 = _
    omega
  · rw [e4,e3,e2,e1]
    refine ⟨by simp only [LeFields.set_length],fun i away => ?_⟩
    fields

private theorem call_adrp (out : Slice Std.U8) (k : Std.Usize) (reg : Std.U32) (target pc : Std.U64) (base : Std.U32)
    (is : 2415919104#u32 ||| reg = base) (w : Std.U32) (r : Slice Std.U8)
    (patch : bald_aarch64_encoding.patch_adr base (distance pc target) = ok w)
    (write : bald_binary_read.endian.ByteOrder.put_at.default
      (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k w = ok r) :
    write_objc_stub.closure.Insts.CoreOpsFunctionFnTupleMut1SliceU8UsizeU32U64PcTuple.call ()
      (out,k,reg,target,pc) = ok r := by
  unfold write_objc_stub.closure.Insts.CoreOpsFunctionFnTupleMut1SliceU8UsizeU32U64PcTuple.call
  simp only [lift,bind_ok,pages_run]
  change (bald_aarch64_encoding.patch_adr (2415919104#u32 ||| reg) _ >>= _) = _
  rw [is]
  exact (Straight.pass patch _).trans write

theorem patch_ldr (base : Std.U32) (target : Std.U64) (x : Std.U32)
    (is : x.bv = ((target.bv &&& 4095#64) >>> 3).setWidth 32) (aligned : target.val % 8 = 0) :
    ∃ r, bald_aarch64_encoding.patch_field base 10#u32 12#u32 x = ok r ∧
      ldrTo r.val (base.bv &&& 0xffc003ff#32) target := by
  have mask : UScalar.cast .U32 (Std.U64.wrapping_sub (Std.U64.wrapping_shl 1#u64 12#u32) 1#u64) = 4095#u32 := by decide
  have room : 32#u32 - 12#u32 = ok 20#u32 := by rw [Straight.sub _ _ (by decide)]; rfl
  have one : 1#u64 <<< 12#u32 = ok 4096#u64 := by rw [Straight.shlBy _ _ (by decide)]; rfl
  have less : 4096#u64 - 1#u64 = ok 4095#u64 := by rw [Straight.sub _ _ (by decide)]; rfl
  have cut : UScalar.cast .U32 4095#u64 = 4095#u32 := by decide
  refine ⟨⟨(base.bv &&& ~~~(4095#32 <<< 10)) ||| ((x.bv &&& 4095#32) <<< 10)⟩,?_,?_⟩
  · straight [bald_aarch64_encoding.patch_field,mask,room,one,less,cut,Straight.shlBy]
  · refine ldr _ _ target aligned ?_ ?_
    · change ((base.bv &&& ~~~(4095#32 <<< 10)) ||| ((x.bv &&& 4095#32) <<< 10)) &&& 4290774015#32 = base.bv &&& 4290774015#32
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      interval_cases k <;> simp
    · change ((base.bv &&& ~~~(4095#32 <<< 10)) ||| ((x.bv &&& 4095#32) <<< 10)).extractLsb' 10 12 = _
      rw [is]
      bitwise using target

/-- An Objective-C stub loads its selector and its dispatcher. -/
theorem objc (out : Slice Std.U8) (field : Std.Usize) (stub selector slot : Std.U64)
    (room : field.val + 32 ≤ out.val.length) (aligned : selector.val % 8 = 0) (aligned' : slot.val % 8 = 0) :
    ∃ after next, write_objc_stub out field stub selector slot = ok after ∧
      next.val = (stub.val + 8) % 2 ^ 64 ∧
      adrpTo (word after.val field.val) 1 stub selector ∧
      ldrTo (word after.val (field.val + 4)) 0xf9400021#32 selector ∧
      adrpTo (word after.val (field.val + 8)) 16 next slot ∧
      ldrTo (word after.val (field.val + 12)) 0xf9400210#32 slot ∧
      word after.val (field.val + 16) = 0xd61f0200 ∧
      word after.val (field.val + 20) = 0xd4200020 ∧ word after.val (field.val + 24) = 0xd4200020 ∧
      word after.val (field.val + 28) = 0xd4200020 ∧ Outside out.val after.val field.val 32 := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  have step : ∀ k : Std.Usize, k.val ≤ 28 → ∃ n, field + k = ok n ∧ Std.Usize.wrapping_add field k = n ∧
      n.val = field.val + k.val := fun k small => Straight.plusSize field k (by omega)
  obtain ⟨n4,a4,w4,is4⟩ := step 4#usize (by decide)
  obtain ⟨n8,a8,w8,is8⟩ := step 8#usize (by decide)
  obtain ⟨n12,a12,w12,is12⟩ := step 12#usize (by decide)
  obtain ⟨n16,a16,w16,is16⟩ := step 16#usize (by decide)
  obtain ⟨n20,a20,w20,is20⟩ := step 20#usize (by decide)
  obtain ⟨n24,a24,w24,is24⟩ := step 24#usize (by decide)
  obtain ⟨n28,a28,w28,is28⟩ := step 28#usize (by decide)
  replace is4 : n4.val = field.val + 4 := is4
  replace is8 : n8.val = field.val + 8 := is8
  replace is12 : n12.val = field.val + 12 := is12
  replace is16 : n16.val = field.val + 16 := is16
  replace is20 : n20.val = field.val + 20 := is20
  replace is24 : n24.val = field.val + 24 := is24
  replace is28 : n28.val = field.val + 28 := is28
  let next : Std.U64 := ⟨stub.bv + 8#64⟩
  have start := start stub
  have second : Pc.at stub 8#u64 = ok next := by
    straight [Pc.at,core.num.wrapping.WrappingU64.add,core.num.wrapping.add]
  obtain ⟨x0,q0,t0⟩ := adrp 0x90000001#u32 1 stub selector (by decide)
  obtain ⟨x1,q1,t1⟩ := patch_ldr 0xf9400021#u32 selector ⟨((selector.bv &&& 4095#64) >>> 3).setWidth 32⟩ rfl aligned
  obtain ⟨x2,q2,t2⟩ := adrp 0x90000010#u32 16 next slot (by decide)
  obtain ⟨x3,q3,t3⟩ := patch_ldr 0xf9400210#u32 slot ⟨((slot.bv &&& 4095#64) >>> 3).setWidth 32⟩ rfl aligned'
  have put : ∀ (o : Slice Std.U8) (k : Std.Usize) (v : Std.U32), o.val.length = out.val.length →
      k.val ≤ field.val + 28 → ∃ r, bald_binary_read.endian.ByteOrder.put_at.default
        (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) o k v = ok r ∧ r.val = set o.val k.val v ∧
          r.val.length = out.val.length := by
    intro o k v len near
    obtain ⟨r,run,is⟩ := put_at o k v (by omega)
    exact ⟨r,run,is,by rw [is,LeFields.set_length,len]⟩
  obtain ⟨o0,p0,e0,l0⟩ := put out field x0 rfl (by omega)
  obtain ⟨o1,p1,e1,l1⟩ := put o0 n4 x1 l0 (by omega)
  obtain ⟨o2,p2,e2,l2⟩ := put o1 n8 x2 l1 (by omega)
  obtain ⟨o3,p3,e3,l3⟩ := put o2 n12 x3 l2 (by omega)
  obtain ⟨o4,p4,e4,l4⟩ := put o3 n16 0xd61f0200#u32 l3 (by omega)
  obtain ⟨o5,p5,e5,l5⟩ := put o4 n20 0xd4200020#u32 l4 (by omega)
  obtain ⟨o6,p6,e6,l6⟩ := put o5 n24 0xd4200020#u32 l5 (by omega)
  obtain ⟨o7,p7,e7,l7⟩ := put o6 n28 0xd4200020#u32 l6 (by omega)
  rw [is4] at e1; rw [is8] at e2; rw [is12] at e3; rw [is16] at e4; rw [is20] at e5; rw [is24] at e6; rw [is28] at e7
  have c0 := call_adrp out field 1#u32 selector stub 0x90000001#u32 (by decide) x0 o0 q0 p0
  have c2 := call_adrp o1 n8 16#u32 slot next 0x90000010#u32 (by decide) x2 o2 q2 p2
  refine ⟨o7,next,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · straight [write_objc_stub,start,second,c0,a4,w4,a8,w8,a12,w12,a16,w16,a20,w20,a24,w24,a28,w28]
    refine (Straight.pass q1 _).trans ?_
    simp only [p1,c2,bind_ok]
    refine (Straight.pass q3 _).trans ?_
    simp only [p3,p4,p5,p6,p7,bind_ok]
  · change (stub.bv + 8#64 : BitVec 64).toNat = _
    rw [BitVec.toNat_add]; rfl
  · rw [e7,e6,e5,e4,e3,e2,e1,e0]; fields; exact t0
  · rw [e7,e6,e5,e4,e3,e2,e1,e0]; fields; exact t1
  · rw [e7,e6,e5,e4,e3,e2,e1,e0]; fields; exact t2
  · rw [e7,e6,e5,e4,e3,e2,e1,e0]; fields; exact t3
  · rw [e7,e6,e5,e4,e3,e2,e1,e0]; fields; rfl
  · rw [e7,e6,e5,e4,e3,e2,e1,e0]; fields; rfl
  · rw [e7,e6,e5,e4,e3,e2,e1,e0]; fields; rfl
  · rw [e7,e6,e5,e4,e3,e2,e1,e0]; fields; rfl
  · refine ⟨l7,fun i away => ?_⟩
    have other : ∀ (a b : List Std.U8) (j : Nat) (v : Std.U32), b = set a j v → a.length = out.val.length →
        field.val ≤ j → j ≤ field.val + 28 → b[i]? = a[i]? := by
      intro a b j v is len first last
      rw [is,LeFields.set_other _ _ _ _ (by omega) (by omega)]
    rw [other _ _ _ _ e7 l6 (by omega) (by omega),other _ _ _ _ e6 l5 (by omega) (by omega),
      other _ _ _ _ e5 l4 (by omega) (by omega),other _ _ _ _ e4 l3 (by omega) (by omega),
      other _ _ _ _ e3 l2 (by omega) (by omega),other _ _ _ _ e2 l1 (by omega) (by omega),
      other _ _ _ _ e1 l0 (by omega) (by omega),other _ _ _ _ e0 rfl (by omega) (by omega)]

#print axioms arm64
#print axioms x86_64
#print axioms arm
#print axioms objc
end MachoStubReach
