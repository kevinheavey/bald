import Straight
import StubBytes
import LeFields
import Ppc64TocSetup

/-! The words and relocation records that ppc64's TOC setup code is read from, in either byte order. -/
open Aeneas Aeneas.Std Result bald_ppc64_toc_setup
namespace TocWords
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Endian := bald_ppc64_toc_setup.bald_binary_read.endian.Endian
abbrev Rela := bald_ppc64_toc_setup.bald_elf_abi.Rela
abbrev Rows := bald_ppc64_toc_setup.bald_reloc_records.Relocations

/-- An ABI whose fields are big-endian or little-endian, with the standard accessors. -/
structure Fields {A : Type} (abi : bald_elf_ppc64.Abi A) (big : Bool) : Prop where
  endian : abi.bald_binary_readendianByteOrderInst.ENDIAN = ok (if big then .Big else .Little)
  get : abi.bald_binary_readendianByteOrderInst.get32 =
    bald_binary_read.endian.ByteOrder.get32.default abi.bald_binary_readendianByteOrderInst
  put : abi.bald_binary_readendianByteOrderInst.put32 = fun b v => bald_binary_read.endian.ByteOrder.put.default
    abi.bald_binary_readendianByteOrderInst U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError b v

theorem v2 : Fields bald_elf_ppc64.V2.Insts.Bald_elf_ppc64Abi false := by
  refine ⟨?_,rfl,rfl⟩
  simp only [bald_elf_ppc64.V2.Insts.Bald_elf_ppc64Abi,bald_elf_ppc64.V2.Insts.Bald_binary_readEndianByteOrder,
    bald_elf_ppc64.V2.Insts.Bald_binary_readEndianByteOrder.ENDIAN]
  rfl

theorem v2_big : Fields bald_elf_ppc64.V2Be.Insts.Bald_elf_ppc64Abi true := by
  refine ⟨?_,rfl,rfl⟩
  simp only [bald_elf_ppc64.V2Be.Insts.Bald_elf_ppc64Abi,bald_elf_ppc64.V2Be.Insts.Bald_binary_readEndianByteOrder,
    bald_elf_ppc64.V2Be.Insts.Bald_binary_readEndianByteOrder.ENDIAN]
  rfl

/-- The number that some bytes store. -/
def value (big : Bool) (l : List Std.U8) : Nat := Stub.unsigned (if big then l.reverse else l)

/-- The word at `k`. -/
def word (big : Bool) (l : List Std.U8) (k : Nat) : Nat := value big (Stub.field l k 4)

theorem parts (l : List Std.U8) (k : Nat) (room : k + 4 ≤ l.length) :
    Stub.field l k 4 = [l[k],l[k+1],l[k+2],l[k+3]] := by
  apply List.ext_getElem
  · simp [Stub.field]; omega
  · intro i a b
    have : i < 4 := by simpa using b
    simp only [Stub.field,List.getElem_take,List.getElem_drop]
    interval_cases i <;> rfl

theorem big_word (a : Std.Array Std.U8 4#usize) : (core.num.U32.from_be_bytes a).val = Stub.unsigned a.val.reverse := by
  have e : (core.num.U32.from_be_bytes a).val = (BitVec.fromBEBytes (a.val.map Std.U8.bv)).toNat := by
    change ((BitVec.fromBEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 32).toNat = _
    simp
  rw [e,← Stub.little,List.map_reverse,BitVec.fromBEBytes]
  simp

theorem big_bytes (v : Std.U32) : (core.num.U32.to_be_bytes v).val = (core.num.U32.to_le_bytes v).val.reverse := by
  simp [core.num.U32.to_be_bytes,core.num.U32.to_le_bytes,BitVec.toBEBytes]

theorem read_exact {A : Type} {abi : bald_elf_ppc64.Abi A} {big : Bool} (fields : Fields abi big) (b : Slice Std.U8) (k : Std.Usize)
    (room : k.val + 4 ≤ b.val.length) : ∃ v, bald_elf_ppc64.field.read32 abi b k = ok v ∧ v.val = word big b.val k.val := by
  have top : b.val.length ≤ Std.Usize.max := b.property
  obtain ⟨m,add,wadd,mv⟩ := Straight.plusSize k 4#usize (by change k.val + 4 ≤ _; omega)
  have mv : m.val = k.val + 4 := mv
  obtain ⟨s,cut,part⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b {start := k, «end» := m} = ok s ∧
      s.val = Stub.field b.val k.val 4 := by
    obtain ⟨s,run,is⟩ := Stub.middle b k m (by omega) (by omega)
    exact ⟨s,run,by rw [is]; simp [Stub.field,mv]⟩
  rw [parts _ _ room] at part
  have at_ (i : Std.Usize) (h : i.val < 4) : Slice.index_usize s i = ok (s.val[i.val]'(by rw [part]; exact h)) := by
    have hs : i.val < s.length := by change i.val < s.val.length; rw [part]; exact h
    obtain ⟨x,run,is⟩ := Straight.result (Slice.index_usize_spec s i hs)
    rw [run,is]
  simp only [bald_elf_ppc64.field.read32,add,wadd,lift,bind_ok,cut,fields.get,bald_binary_read.endian.ByteOrder.get32.default,
    at_ 0#usize (by decide),at_ 1#usize (by decide),at_ 2#usize (by decide),at_ 3#usize (by decide),fields.endian]
  cases big
  · simp only [Bool.false_eq_true,ite_false,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes]
    refine ⟨_,rfl,?_⟩
    rw [Stub.word32,word,value,parts _ _ room]
    simp [part]
  · simp only [ite_true,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes]
    refine ⟨_,rfl,?_⟩
    rw [big_word,word,value,parts _ _ room]
    simp [part]

theorem write_exact {A : Type} {abi : bald_elf_ppc64.Abi A} {big : Bool} (fields : Fields abi big) (b : Slice Std.U8) (k : Std.Usize)
    (v : Std.U32) (room : k.val + 4 ≤ b.val.length) :
    ∃ r new, bald_elf_ppc64.field.write32 abi (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) b k v = ok r ∧
      r.val = b.val.setSlice! k.val new ∧ new.length = 4 ∧ value big new = v.val := by
  obtain ⟨w,encode,len,is⟩ : ∃ w : Std.Array Std.U8 4#usize,
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes v (if big then .Big else .Little) = ok w ∧
      w.val.length = 4 ∧ value big w.val = v.val := by
    cases big
    · exact ⟨_,rfl,(core.num.U32.to_le_bytes v).property,LeFields.value32 v⟩
    · exact ⟨_,rfl,(core.num.U32.to_be_bytes v).property,by
        simp only [value,ite_true]
        rw [big_bytes,List.reverse_reverse,LeFields.value32]⟩
  have same : w.to_slice.val = w.val := by simp [Array.to_slice]
  obtain ⟨m,s,back,r,add,wadd,cut,_,put,are⟩ := LeFields.store b w.to_slice k 4#usize (by rw [same]; exact len) room
  have top : b.val.length ≤ Std.Usize.max := b.property
  obtain ⟨m',add',_,mv⟩ := Straight.plusSize k 4#usize (by change k.val + 4 ≤ _; omega)
  obtain rfl : m' = m := by simpa [add'] using add
  have mv : m'.val = k.val + 4 := mv
  have four : s.val.length = 4 := by
    obtain ⟨⟨s',_⟩,cut',_,n,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨k,m'⟩ b
      (by change k.val ≤ m'.val; omega) (by change m'.val ≤ b.val.length; omega))
    have : ok (s',_) = ok (s,back) := cut'.symm.trans cut
    obtain rfl : s' = s := by have := this; simp at this; exact this.1
    have : s'.val.length = m'.val - k.val := n
    omega
  obtain ⟨⟨h,rest⟩,open_,_,hlen,close⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
    ({ «end» := 4#usize } : core.ops.range.RangeTo Std.Usize) s (by change 4 ≤ s.val.length; omega))
  obtain ⟨c,copy,is_c⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 h w.to_slice (by
    change h.val.length = w.to_slice.val.length
    have : h.val.length = 4 := hlen
    rw [same]; omega))
  subst is_c
  have whole : rest w.to_slice = w.to_slice := by
    apply (Slice.eq_iff _ _).mpr
    rw [close,same]
    simp [List.setSlice!,four,len]
  have stored : abi.bald_binary_readendianByteOrderInst.put32 s v = ok w.to_slice := by
    rw [fields.put]
    dsimp only
    unfold bald_binary_read.endian.ByteOrder.put.default
    refine (Straight.pass (x := 4#usize) (by simp [U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE]) _).trans ?_
    refine (Straight.pass (x := (h,rest)) open_ _).trans ?_
    refine (Straight.pass fields.endian _).trans ?_
    refine (Straight.pass encode _).trans ?_
    refine (Straight.pass (x := w.to_slice) rfl _).trans ?_
    refine (Straight.pass copy _).trans ?_
    exact congrArg ok whole
  refine ⟨r,w.val,?_,by rw [are,same],len,is⟩
  unfold bald_elf_ppc64.field.write32
  first
  | refine (Straight.pass add _).trans ?_
  | refine (Straight.pass (congrArg ok wadd) _).trans ?_
  refine (Straight.pass (x := (s,back)) cut _).trans ?_
  refine (Straight.pass stored _).trans ?_
  exact congrArg ok put

/-- A relocation record as numbers. -/
structure Row where
  offset : Nat
  sym : Nat
  kind : Nat
  addend : Int
deriving DecidableEq

def native (r : Rela) : Row := ⟨r.r_offset.val,r.r_info.val / 2 ^ 32,r.r_info.val % 2 ^ 32,r.r_addend.val⟩

/-- A compact record keeps 20 bits of symbol above 12 bits of type. -/
def compact (r : bald_reloc_records.CompactRela) : Row := ⟨r.offset.val,r.info.val / 2 ^ 12,r.info.val % 2 ^ 12,r.addend.val⟩

def row : Rows → Nat → Option Row
  | .Full rows, i => rows.val[i]?.map native
  | .Compact rows, i => rows.val[i]?.map compact

private theorem narrow (x : Std.U64) (h : x.val < 2 ^ 32) :
    ∃ y : Std.U32, core.convert.num.TryFromU32U64.try_from x = ok (.Ok y) ∧ y.val = x.val := by
  obtain ⟨r,go,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec x)
  obtain ⟨y,rfl,yv⟩ := fits (by scalar_tac)
  exact ⟨y,go,yv⟩

theorem sym_exact (r : Rela) : ∃ v, bald_elf_abi.Rela.sym r = ok v ∧ v.val = (native r).sym := by
  have small := r.r_info.hmax
  change r.r_info.val < 2 ^ 64 at small
  have ran := Straight.shr r.r_info 32#i32 (by decide)
  have wran := Straight.shrU64 r.r_info 32#i32 (by decide)
  have v : (⟨r.r_info.bv >>> (32#i32 : Std.I32).toNat⟩ : Std.U64).val = r.r_info.val / 2 ^ 32 := by
    change (r.r_info.bv >>> 32).toNat = r.r_info.bv.toNat / 2 ^ 32
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  obtain ⟨y,go,yv⟩ := narrow _ (by rw [v]; omega)
  refine ⟨y,?_,yv.trans v⟩
  unfold bald_elf_abi.Rela.sym
  simp only [ran,wran,lift,bind_ok,go,core.result.Result.expect]

theorem kind_exact (r : Rela) : ∃ v, bald_elf_abi.Rela.rtype r = ok v ∧ v.val = (native r).kind := by
  have v : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX : Std.U64).val = r.r_info.val % 2 ^ 32 := by
    have m : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2 ^ 32 - 1 := by
      have : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = core.num.U32.MAX.val := by simp
      rw [this]; decide +kernel
    rw [UScalar.val_and,m,Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨y,go,yv⟩ := narrow _ (by rw [v]; omega)
  refine ⟨y,?_,yv.trans v⟩
  unfold bald_elf_abi.Rela.rtype
  simp only [lift,bind_ok,go,core.result.Result.expect]

theorem decode_exact (c : bald_reloc_records.CompactRela) :
    ∃ r, bald_reloc_records.CompactRela.decode c = ok r ∧ native r = compact c := by
  have bits : bald_reloc_records.KIND_BITS = 12#u32 := by simp [bald_reloc_records.KIND_BITS]
  have one : (1#u32 <<< 12#u32 : Result Std.U32) = ok 4096#u32 := by rw [Straight.shlBy _ _ (by decide)]; rfl
  have wone : Std.U32.wrapping_shl 1#u32 12#u32 = 4096#u32 := by decide
  have mask : (4096#u32 - 1#u32 : Result Std.U32) = ok 4095#u32 := by rw [Straight.sub _ _ (by decide)]; rfl
  have wmask : Std.U32.wrapping_sub 4096#u32 1#u32 = 4095#u32 := by decide
  have high := Straight.shrBy c.info 12#u32 (by decide)
  have whigh := Straight.shrU32By c.info 12#u32 (by decide)
  have small := c.info.hmax
  change c.info.val < 2 ^ 32 at small
  have hv : (⟨c.info.bv >>> (12#u32 : Std.U32).val⟩ : Std.U32).val = c.info.val / 2 ^ 12 := by
    change (c.info.bv >>> 12).toNat = c.info.bv.toNat / 2 ^ 12
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have lv : (c.info &&& 4095#u32).val = c.info.val % 2 ^ 12 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 12
  unfold bald_reloc_records.CompactRela.decode
  simp only [bits,one,wone,mask,wmask,high,whigh,lift,bind_ok]
  generalize (⟨c.info.bv >>> (12#u32 : Std.U32).val⟩ : Std.U32) = h at hv ⊢
  generalize c.info &&& 4095#u32 = l at lv ⊢
  have hw : (core.convert.num.FromU64U32.from h).val = h.val := by simp
  have lw : (core.convert.num.FromU64U32.from l).val = l.val := by simp
  have up := Straight.shl (core.convert.num.FromU64U32.from h) 32#i32 (by decide)
  have wup := Straight.shlU64 (core.convert.num.FromU64U32.from h) 32#i32 (by decide)
  simp only [up,wup,bind_ok]
  refine ⟨_,rfl,?_⟩
  have info : ((⟨(core.convert.num.FromU64U32.from h).bv <<< (32#i32 : Std.I32).toNat⟩ : Std.U64) |||
      core.convert.num.FromU64U32.from l).val = 2 ^ 32 * h.val + l.val := by
    rw [UScalar.val_or,lw]
    have s : (⟨(core.convert.num.FromU64U32.from h).bv <<< (32#i32 : Std.I32).toNat⟩ : Std.U64).val = h.val <<< 32 := by
      change ((core.convert.num.FromU64U32.from h).bv <<< 32).toNat = _
      rw [BitVec.toNat_shiftLeft]
      change (core.convert.num.FromU64U32.from h).val <<< 32 % 2 ^ 64 = _
      rw [hw,Nat.shiftLeft_eq]; omega
    rw [s,← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq,Nat.mul_comm]
  simp only [native,compact,info,Row.mk.injEq]
  refine ⟨by simp,by omega,by omega,by simp⟩

theorem get_exact (rows : Rows) (i : Std.Usize) :
    ∃ o, bald_reloc_records.Relocations.get rows i = ok o ∧ o.map native = row rows i.val := by
  cases rows with
  | Full rows =>
    refine ⟨rows.val[i.val]?,?_,rfl⟩
    unfold bald_reloc_records.Relocations.get
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Rela) rows i = ok rows.val[i.val]? := rfl
    exact (Straight.pass got _).trans rfl
  | Compact rows =>
    unfold bald_reloc_records.Relocations.get
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_reloc_records.CompactRela) rows i = ok rows.val[i.val]? := rfl
    simp only [got,bind_ok,row]
    cases rows.val[i.val]? with
    | none => exact ⟨none,rfl,rfl⟩
    | some c =>
      obtain ⟨r,run,is⟩ := decode_exact c
      refine ⟨some r,?_,by simp [is]⟩
      exact (Straight.pass run _).trans rfl

theorem inside (rows : Rows) (i : Nat) {r} (h : row rows i = some r) : i < Std.Usize.max := by
  cases rows with
  | Full rows =>
    obtain ⟨_,g,_⟩ := Option.map_eq_some_iff.mp h
    have := (List.getElem?_eq_some_iff.mp g).1
    have : rows.val.length ≤ Std.Usize.max := rows.property
    omega
  | Compact rows =>
    obtain ⟨_,g,_⟩ := Option.map_eq_some_iff.mp h
    have := (List.getElem?_eq_some_iff.mp g).1
    have : rows.val.length ≤ Std.Usize.max := rows.property
    omega

private theorem cleared {n : Nat} (x : BitVec n) (k : Nat) (m : BitVec n) (h : ∀ i, i < n → m.getLsbD i = decide (k ≤ i)) :
    (x &&& m).toNat = x.toNat / 2 ^ k * 2 ^ k := by
  have e : x &&& m = x >>> k <<< k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    rw [BitVec.getLsbD_and,h i lt,BitVec.getLsbD_shiftLeft]
    by_cases le : k ≤ i
    · simp [le,lt,Nat.not_lt.mpr le,BitVec.getLsbD_ushiftRight,Nat.add_sub_cancel' le]
    · simp [le,Nat.lt_of_not_le le]
  rw [e,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt)

/-- The instruction that holds the field at `offset`. -/
def place (offset : Nat) : Nat := offset % 2 ^ UScalarTy.Usize.numBits / 4 * 4

theorem insn_exact (x : Std.U64) :
    ∃ v, bald_elf_ppc64.field.insn (UScalar.cast .Usize x) = ok v ∧ v.val = place x.val := by
  refine ⟨UScalar.cast .Usize x &&& ~~~3#usize,by unfold bald_elf_ppc64.field.insn; exact (Straight.pass rfl _).trans rfl,?_⟩
  change ((UScalar.cast .Usize x).bv &&& ~~~(3#usize : Std.Usize).bv).toNat = _
  rw [cleared _ 2]
  · change (UScalar.cast .Usize x).val / 4 * 4 = _
    rw [UScalar.cast_val_eq]; rfl
  · intro i lt
    rw [BitVec.getLsbD_not]
    have three : (3#usize : Std.Usize).bv.getLsbD i = decide (i < 2) := by
      change Nat.testBit (3#usize : Std.Usize).val i = _
      exact Nat.testBit_two_pow_sub_one 2 i
    rw [three]
    simp only [lt,decide_true,Bool.true_and]
    by_cases le : i < 2 <;> first | (simp [le]; done) | (simp [le]; omega)

theorem upper (v : Std.U32) : (v &&& 4294901760#u32).val = v.val / 65536 * 65536 := by
  rw [UScalar.val,Straight.bvAnd]
  exact cleared _ 16 _ (by decide)

theorem lower (v : Std.U32) : (v &&& 65535#u32).val = v.val % 65536 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16

end TocWords
