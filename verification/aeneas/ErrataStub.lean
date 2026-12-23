import ErrataWords

/-! The fixes for the Cortex-A53 errata: a stub that takes an instruction out of line, and an ADR in place of an ADRP. -/
open Aeneas Aeneas.Std Result ControlFlow bald_aarch64_errata ErrataWords
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
namespace ErrataStub

/-- Indexing the image like a slice. -/
abbrev image := core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)

/-- A `b` at one address to another. -/
def Jumps (w : Std.U32) (from_ to_ : Nat) : Prop :=
  w.bv.extractLsb' 26 6 = 5#6 ∧ (from_ : Int) + 4 * (w.bv.extractLsb' 0 26).toInt = to_

private theorem branch_bits (a b : Std.U64) : ∃ w, branch a b = ok w ∧ w.bv.extractLsb' 26 6 = 5#6 ∧ w.bv.extractLsb' 0 26 = (b.bv - a.bv).extractLsb' 2 26 := by
  refine ⟨_,by straight [branch,bald_aarch64_encoding.patch_field,Straight.shlBy,Straight.sub],?_,?_⟩
  · bitwise [core.num.U64.wrapping_sub] using a
  · bitwise [core.num.U64.wrapping_sub] using a

private theorem field_value (d : BitVec 64) (whole : d.toInt % 4 = 0) (low : -2 ^ 27 ≤ d.toInt) (high : d.toInt < 2 ^ 27) :
    4 * (d.extractLsb' 2 26).toInt = d.toInt := by
  have lt := d.isLt
  have n : (d.extractLsb' 2 26).toNat = d.toNat / 4 % 2 ^ 26 := by
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  rw [BitVec.toInt_eq_toNat_cond] at whole low high ⊢
  rw [BitVec.toInt_eq_toNat_cond,n]
  split_ifs at * <;> omega

theorem branch_exact (a b : Std.U64) (aa : a.val % 4 = 0) (ab : b.val % 4 = 0) (near : (a.val - b.val : Int).natAbs < 2 ^ 27) :
    ∃ w, branch a b = ok w ∧ Jumps w a.val b.val := by
  obtain ⟨w,run,op,field⟩ := branch_bits a b
  have la : a.val < 2 ^ 64 := a.bv.isLt
  have lb : b.val < 2 ^ 64 := b.bv.isLt
  have d : (b.bv - a.bv).toInt = (b.val : Int) - a.val := by
    rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_sub]
    rw [show a.bv.toNat = a.val from rfl,show b.bv.toNat = b.val from rfl]
    split <;> omega
  refine ⟨w,run,op,?_⟩
  rw [field,field_value _ (by omega) (by omega) (by omega),d]
  omega

private theorem adr_exact (w : Std.U32) : is_adr w = ok (decide (w.bv &&& 0x9f000000#32 = 0x10000000#32)) := by
  have : (w &&& 2667577344#u32 = 268435456#u32) ↔ w.bv &&& 0x9f000000#32 = 0x10000000#32 :=
    ⟨fun h => congrArg UScalar.bv h,fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
  simp only [is_adr,lift,bind_ok,bind_tc_ok,this]

private theorem output (out : Slice Std.U8) (k : Std.Usize) (room : k.val + 4 ≤ out.val.length) :
    output_word image.indexInst out k = ok (read out.val k.val) := by
  have top := out.property
  obtain ⟨n,add,wadd,is⟩ := Straight.plusSize k 4#usize (by change k.val + 4 ≤ _; omega)
  have is : n.val = k.val + 4 := is
  obtain ⟨s,cut,same⟩ := Stub.middle out k n (by omega) (by omega)
  have cut : image.indexInst.index out ⟨k,n⟩ = ok s := cut
  have zero : (0#usize : Std.Usize).val = 0 := by simp
  have len : s.val.length = 4 := by rw [same]; simp; omega
  have value : ErrataWords.read s.val (0#usize : Std.Usize).val = ErrataWords.read out.val k.val := by
    unfold ErrataWords.read LeFields.word
    rw [zero,List.drop_zero,List.take_of_length_le (by omega),same,show n.val - k.val = 4 by omega]
  unfold output_word
  simp only [add,wadd,lift,bind_ok,bind_tc_ok,cut,word_exact s 0#usize (by rw [zero]; omega),value]

private theorem put (out : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ out.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default
        (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError image out k v = ok r ∧ r.val = LeFields.set out.val k.val v := by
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

/-- The stub gets the instruction and a branch to the one after the site, and the site a branch to the stub. If the instruction has become an ADR,
it stays and the stub is zero. No other byte changes. -/
theorem write_exact (out : Slice Std.U8) (site stub : Std.Usize) (patch : bald_aarch64_errata_types.Patch)
    (insite : site.val + 4 ≤ out.val.length) (instub : stub.val + 8 ≤ out.val.length) (apart : site.val + 4 ≤ stub.val ∨ stub.val + 8 ≤ site.val)
    (asite : patch.site.val % 4 = 0) (astub : patch.stub.val % 4 = 0) (lsite : patch.site.val + 4 ≤ Std.U64.max) (lstub : patch.stub.val + 4 ≤ Std.U64.max)
    (near : (patch.site.val - patch.stub.val : Int).natAbs < 2 ^ 27) :
    ∃ r, write image out site stub patch = ok r ∧ r.val.length = out.val.length ∧
      let moved := read out.val site.val
      if moved.bv &&& 0x9f000000#32 = 0x10000000#32 then
        ∀ i, r.val[i]? = if stub.val ≤ i ∧ i < stub.val + 8 then some 0#u8 else out.val[i]?
      else read r.val stub.val = moved ∧ Jumps (read r.val (stub.val + 4)) (patch.stub.val + 4) (patch.site.val + 4) ∧
        Jumps (read r.val site.val) patch.site.val patch.stub.val ∧
        ∀ i, (i < site.val ∨ site.val + 4 ≤ i) → (i < stub.val ∨ stub.val + 8 ≤ i) → r.val[i]? = out.val[i]? := by
  have top := out.property
  have four : (4#usize : Std.Usize).val = 4 := by simp
  have c64 : (4#u64 : Std.U64).val = 4 := by simp
  have size : UScalar.cast .Usize STUB_SIZE = 8#usize := by
    apply UScalar.eq_of_val_eq
    rcases System.Platform.numBits_eq with h | h <;> simp [STUB_SIZE,h]
  obtain ⟨e,adde,wadde,ise⟩ := Straight.plusSize stub 8#usize (by change stub.val + 8 ≤ _; omega)
  have ise : e.val = stub.val + 8 := ise
  unfold write
  simp only [output out site insite,adr_exact,bind_ok,bind_tc_ok,lift,size,decide_eq_true_eq]
  by_cases a : (read out.val site.val).bv &&& 0x9f000000#32 = 0x10000000#32
  · simp only [a,ite_true,adde,wadde,bind_ok,bind_tc_ok]
    obtain ⟨⟨s,back⟩,cut,iss,len,put⟩ := Straight.result
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨stub,e⟩ out (by change stub.val ≤ e.val; omega) (by change e.val ≤ out.val.length; omega))
    have cut : image.index_mut out ⟨stub,e⟩ = ok (s,back) := cut
    obtain ⟨z,fill,isz⟩ : ∃ z, core.slice.Slice.fill core.clone.CloneU8 s 0#u8 = ok z ∧ z.val = List.replicate s.val.length 0#u8 := by
      obtain ⟨z,run,_,is⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp [core.clone.CloneU8]))
      exact ⟨z,run,is⟩
    simp only [cut,fill,bind_ok,bind_tc_ok,uncurry]
    have len : s.val.length = 8 := by change s.val.length = e.val - stub.val at len; omega
    have same : (back z).val = out.val.take stub.val ++ List.replicate 8 0#u8 ++ out.val.drop (stub.val + 8) := by
      rw [put]
      change (out.setSlice! stub.val z.val).val = _
      rw [Slice.setSlice!_val,isz,len,List.setSlice!]
      have : min (List.replicate 8 0#u8).length (out.val.length - stub.val) = 8 := by simp; omega
      simp only [this]
      simp
    refine ⟨_,rfl,by rw [same]; simp; omega,fun i => ?_⟩
    rw [same,List.append_assoc]
    by_cases low : i < stub.val
    · rw [List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt low,ite_eq_right (by omega)]
    · by_cases high : i < stub.val + 8
      · rw [List.getElem?_append_right (by simp; omega),List.getElem?_append_left (by simp; omega),ite_eq_left ⟨by omega,high⟩,List.getElem?_replicate,
          ite_eq_left (by simp; omega)]
      · rw [List.getElem?_append_right (by simp; omega),List.getElem?_append_right (by simp; omega),ite_eq_right (by omega),List.getElem?_drop]
        congr 1; simp; omega
  · simp only [a,ite_false]
    obtain ⟨o1,p1,e1⟩ := put out stub (read out.val site.val) (by omega)
    obtain ⟨b1,ab1,wb1,isb1⟩ := Straight.plus64 patch.stub 4#u64 (by omega)
    obtain ⟨b2,ab2,wb2,isb2⟩ := Straight.plus64 patch.site 4#u64 (by omega)
    obtain ⟨back,runb,jumpb⟩ := branch_exact b1 b2 (by omega) (by omega) (by omega)
    obtain ⟨to_stub,runs,jumps⟩ := branch_exact patch.site patch.stub asite astub near
    obtain ⟨s4,add4,wadd4,is4⟩ := Straight.plusSize stub 4#usize (by omega)
    obtain ⟨o2,p2,e2⟩ := put o1 s4 back (by rw [e1,LeFields.set_length]; omega)
    obtain ⟨o3,p3,e3⟩ := put o2 site to_stub (by rw [e2,e1,LeFields.set_length,LeFields.set_length]; omega)
    rw [is4,four] at e2
    refine ⟨o3,by simp only [p1,ab1,wb1,ab2,wb2,runb,add4,wadd4,p2,runs,lift,bind_ok,bind_tc_ok]; exact p3,by rw [e3,e2,e1]; simp only [LeFields.set_length],?_⟩
    rw [isb1,isb2,c64] at jumpb
    refine ⟨read_of ?_,?_,?_,fun i si st => ?_⟩
    · rw [e3,e2,e1]; fields
    · rw [read_of (v := back) (by rw [e3,e2,e1]; fields)]; exact jumpb
    · rw [read_of (v := to_stub) (by rw [e3,e2,e1]; fields)]; exact jumps
    · rw [e3,e2,e1]; fields

/-- The 21-bit immediate of an ADR or ADRP. -/
def adrField (w : BitVec 32) : BitVec 21 := w.extractLsb' 5 19 ++ w.extractLsb' 29 2

/-- How far the page that an ADRP at `address` computes is from the ADRP. -/
def away (adrp : Std.U32) (address : Nat) : Int := (adrField adrp.bv).toInt * 4096 - (address % 4096 : Nat)

/-- The ADRP `back` bytes before the site starts a sequence that the site ends. -/
def Starts (l : Bytes) (site address back : Nat) : Prop :=
  back ≤ site ∧ back ≤ address ∧ ((address - back) % 4096 = 0xff8 ∨ (address - back) % 4096 = 0xffc) ∧
    addressed (ErrataWords.read l (site - back)) (ErrataWords.read l (site - back + 4)) (ErrataWords.read l site)

instance (l : Bytes) (site address back : Nat) : Decidable (Starts l site address back) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem immediate (w : Std.U32) : ∃ r, bald_aarch64_encoding.adr_immediate w = ok r ∧ r.bv = (adrField w.bv).signExtend 64 := by
  refine ⟨_,by straight [bald_aarch64_encoding.adr_immediate],?_⟩
  bitwise [adrField,BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last] using w

private theorem page_bits (x : BitVec 64) : (x &&& 0xfffffffffffff000#64).toNat = x.toNat / 4096 * 4096 := by
  have h : x &&& 0xfffffffffffff000#64 = (x >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    interval_cases k <;> simp
  have small : x.toNat < 2 ^ 64 := x.isLt
  rw [h,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

private theorem distance (x : BitVec 64) (f : BitVec 21) :
    ((x &&& 0xfffffffffffff000#64) + (f.signExtend 64) <<< 12 - x).toInt = f.toInt * 4096 - (x.toNat % 4096 : Nat) := by
  have small : x.toNat < 2 ^ 64 := x.isLt
  have low := BitVec.le_toInt f
  have high := BitVec.toInt_lt (x := f)
  have n : (f.signExtend 64).toInt = f.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have lt := (f.signExtend 64).isLt
  rw [BitVec.toInt_eq_toNat_cond] at n
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_sub,BitVec.toNat_add,page_bits,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  generalize f.toInt = t at *
  generalize (f.signExtend 64).toNat = m at *
  split_ifs at * <;> omega

private theorem place (base : Std.U32) (offset : Std.I64) :
    ∃ r, bald_aarch64_encoding.patch_adr base offset = ok r ∧ adrField r.bv = offset.bv.setWidth 21 ∧ r.bv &&& 0x9f00001f#32 = base.bv &&& 0x9f00001f#32 := by
  refine ⟨_,by straight [bald_aarch64_encoding.patch_adr],?_,?_⟩
  · bitwise [adrField] using base
  · bitwise using base

private theorem narrow (x : Std.I64) (low : -2 ^ 20 ≤ x.val) (high : x.val < 2 ^ 20) : (x.bv.setWidth 21).toInt = x.val := by
  have lt := x.bv.isLt
  change -2 ^ 20 ≤ x.bv.toInt at low
  change x.bv.toInt < 2 ^ 20 at high
  change _ = x.bv.toInt
  rw [BitVec.toInt_eq_toNat_cond] at low high ⊢
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth]
  split_ifs at * <;> omega

private theorem window (x a b : Std.I64) (low : a.val = -2 ^ 20) (high : b.val = 2 ^ 20) :
    core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 {start := a, «end» := b} x =
      ok (decide (-2 ^ 20 ≤ x.val ∧ x.val < 2 ^ 20)) := by
  by_cases l : -2 ^ 20 ≤ x.val <;>
    simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI64.le,core.cmp.impls.PartialOrdI64.lt,IScalar.le_equiv,IScalar.lt_equiv,low,high] <;>
    simp at l <;> simp [l]

/-- What the first sequence found becomes. -/
def Fixed (out : Slice Std.U8) (site address back : Nat) (r : Bool × Slice Std.U8) : Prop :=
  let adrp := ErrataWords.read out.val (site - back)
  let d := away adrp (address - back)
  if -2 ^ 20 ≤ d ∧ d < 2 ^ 20 then
    r.1 = true ∧ ∃ adr, r.2.val = LeFields.set out.val (site - back) adr ∧ adr.bv &&& 0x9f00001f#32 = 0x10000000#32 ||| (adrp.bv &&& 0x1f#32) ∧
      (adrField adr.bv).toInt = d
  else r = (false,out)

private theorem body (out : Slice Std.U8) (site back : Std.Usize) (address : Std.U64) (rest : List Std.Usize) (inside : site.val + 4 ≤ out.val.length)
    (far : 8 ≤ back.val) (small : back.val ≤ 12) :
    if Starts out.val site.val address.val back.val then ∃ r, adr_fix_loop.body image out site address ⟨back :: rest⟩ = ok (.done r) ∧ Fixed out site.val address.val back.val r
    else adr_fix_loop.body image out site address ⟨back :: rest⟩ = ok (.cont ⟨rest⟩) := by
  have top := out.property
  have four : (4#usize : Std.Usize).val = 4 := by simp
  have wide : (UScalar.cast .U64 back).val = back.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change back.val < 2 ^ 64; omega)
  have s1 := Std.Usize.checked_sub_bv_spec site back
  have s2 := Std.U64.checked_sub_bv_spec address (UScalar.cast .U64 back)
  unfold adr_fix_loop.body
  simp only [core.array.iter.IntoIter.next,lift,bind_ok,bind_tc_ok,uncurry]
  cases c1 : Std.Usize.checked_sub site back with
  | none =>
    rw [c1] at s1
    simp only at s1
    rw [ite_eq_right (fun h : Starts _ _ _ _ => by have := h.1; omega)]
  | some at_ =>
  cases c2 : Std.U64.checked_sub address (UScalar.cast .U64 back) with
  | none =>
    rw [c2] at s2
    simp only [wide] at s2
    rw [ite_eq_right (fun h : Starts _ _ _ _ => by have := h.2.1; omega)]
  | some p =>
  rw [c1] at s1
  rw [c2] at s2
  simp only [wide] at s1 s2
  have isa : at_.val = site.val - back.val := by omega
  have isp : p.val = address.val - back.val := by omega
  obtain ⟨n,add,wadd,isn⟩ := Straight.plusSize at_ 4#usize (by omega)
  have mask : (p &&& 4095#u64).val = p.val % 4096 := by rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod p.val 12
  by_cases last : p.val % 4096 = 0xff8 ∨ p.val % 4096 = 0xffc
  case neg =>
    rw [ite_eq_right (fun h : Starts _ _ _ _ => last (by rw [isp]; exact h.2.2.1))]
    simp only [output out at_ (by omega),bind_ok,bind_tc_ok]
    split
    · rename_i h; rw [h] at mask; exact absurd (Or.inl mask.symm) last
    · rename_i h; rw [h] at mask; exact absurd (Or.inr mask.symm) last
    · exact (Straight.pass rfl _).trans rfl
  have pick : p &&& 4095#u64 = 4088#u64 ∨ p &&& 4095#u64 = 4092#u64 := by
    rcases last with h | h
    · exact .inl (UScalar.eq_of_val_eq (mask.trans h))
    · exact .inr (UScalar.eq_of_val_eq (mask.trans h))
  have r0 := output out at_ (by omega)
  have r4 := output out n (by omega)
  have r8 := output out site inside
  rw [isn,four] at r4
  rw [isa] at r0 r4
  by_cases seq : addressed (ErrataWords.read out.val (site.val - back.val)) (ErrataWords.read out.val (site.val - back.val + 4)) (ErrataWords.read out.val site.val) = true
  case neg =>
    rw [ite_eq_right (fun h : Starts _ _ _ _ => seq h.2.2.2)]
    simp only [ite_true,add,wadd,r0,r4,r8,addressed_exact,seq,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
    split <;> exact Straight.pass rfl _
  rw [ite_eq_left ⟨by omega,by omega,by rw [← isp]; exact last,seq⟩]
  obtain ⟨imm,decode,isi⟩ := immediate (ErrataWords.read out.val (site.val - back.val))
  simp only [ite_true,add,wadd,r0,r4,r8,addressed_exact,seq,decode,bind_ok,bind_tc_ok]
  split
  case h_3 a b => exact (pick.elim a b).elim
  all_goals
    straight [bind_tc_ok,ite_true]
    generalize eb : (⟨Std.I64.bv 1#i64 <<< Std.I32.toNat 20#i32⟩ : Std.I64) = b
    have vb : b.val = 2 ^ 20 := by rw [← eb]; decide
    generalize ea : Std.I64.wrapping_neg b = a
    have va : a.val = -2 ^ 20 := by rw [← ea,← eb]; decide
    generalize eq : UScalar.hcast .I64 (core.num.U64.wrapping_sub (core.num.U64.wrapping_add (p &&& ~~~4095#u64)
      (IScalar.hcast UScalarTy.U64 (⟨imm.bv <<< Std.I32.toNat 12#i32⟩ : Std.I64))) p) = d
    have isd : d.val = away (ErrataWords.read out.val (site.val - back.val)) (address.val - back.val) := by
      have bits : d.bv = (p.bv &&& 0xfffffffffffff000#64) + (adrField (ErrataWords.read out.val (site.val - back.val)).bv).signExtend 64 <<< 12 - p.bv := by
        rw [← eq,← isi]
        change (((p.bv &&& 0xfffffffffffff000#64) + (imm.bv <<< 12).signExtend 64) - p.bv).setWidth 64 = _
        rw [BitVec.setWidth_eq,BitVec.signExtend_eq]
      rw [away,← isp]
      exact (congrArg BitVec.toInt bits).trans (distance p.bv _)
    unfold Fixed
    simp only [← isd,window d a b va vb,bind_ok,bind_tc_ok]
    by_cases near : -2 ^ 20 ≤ d.val ∧ d.val < 2 ^ 20
    · obtain ⟨adr,run,field,kept⟩ := place (268435456#u32 ||| ErrataWords.read out.val (site.val - back.val) &&& 31#u32) d
      obtain ⟨o,store,iso⟩ := put out at_ adr (by omega)
      refine ⟨(true,o),?_,?_⟩
      · simp only [near,and_self,decide_true,ite_true,run,store,bind_ok,bind_tc_ok]
      · rw [ite_eq_left near]
        refine ⟨rfl,adr,by rw [← isa]; exact iso,?_,by rw [field,narrow d near.1 near.2]⟩
        rw [kept]
        change (0x10000000#32 ||| (ErrataWords.read out.val (site.val - back.val)).bv &&& 0x1f#32) &&& 0x9f00001f#32 = _
        generalize (ErrataWords.read out.val (site.val - back.val)).bv = w
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        interval_cases k <;> simp
    · refine ⟨(false,out),?_,by rw [ite_eq_right near]⟩
      simp only [near,decide_false,Bool.false_eq_true,ite_false]

/-- The first ADRP, 8 or 12 bytes back, that starts a sequence becomes an ADR of the same register for the same page, if one reaches.
Otherwise nothing changes, and the result says which. -/
theorem adr_fix_exact (out : Slice Std.U8) (site : Std.Usize) (address : Std.U64) (inside : site.val + 4 ≤ out.val.length) :
    ∃ r, adr_fix image out site address = ok r ∧
      match [8,12].find? (fun back => Starts out.val site.val address.val back) with
      | none => r = (false,out)
      | some back => Fixed out site.val address.val back r := by
  have eight : (8#usize : Std.Usize).val = 8 := by simp
  have twelve : (12#usize : Std.Usize).val = 12 := by simp
  have first := body out site 8#usize address [12#usize] inside (by omega) (by omega)
  have second := body out site 12#usize address [] inside (by omega) (by omega)
  rw [eight] at first
  rw [twelve] at second
  unfold adr_fix
  simp only [core.array.iter.IntoIter.into_iter,bind_ok,bind_tc_ok,Array.make]
  change ∃ r, adr_fix_loop image ⟨[8#usize,12#usize]⟩ out site address = ok r ∧ _
  by_cases a : Starts out.val site.val address.val 8
  · rw [ite_eq_left a] at first
    obtain ⟨r,run,is⟩ := first
    refine ⟨r,?_,by simpa [a] using is⟩
    rw [adr_fix_loop,loop.eq_def]
    simp only [run,bind_ok,bind_tc_ok]
  · rw [ite_eq_right a] at first
    by_cases b : Starts out.val site.val address.val 12
    · rw [ite_eq_left b] at second
      obtain ⟨r,run,is⟩ := second
      refine ⟨r,?_,by simpa [a,b] using is⟩
      rw [adr_fix_loop,loop.eq_def]
      simp only [first,bind_ok,bind_tc_ok]
      rw [loop.eq_def]
      simp only [run,bind_ok,bind_tc_ok]
    · rw [ite_eq_right b] at second
      refine ⟨(false,out),?_,by simp [a,b]⟩
      rw [adr_fix_loop,loop.eq_def]
      simp only [first,bind_ok,bind_tc_ok]
      rw [loop.eq_def]
      simp only [second,bind_ok,bind_tc_ok]
      rw [loop.eq_def]
      simp only [adr_fix_loop.body,core.array.iter.IntoIter.next,bind_ok,bind_tc_ok,uncurry]

#print axioms write_exact
#print axioms adr_fix_exact

end ErrataStub
