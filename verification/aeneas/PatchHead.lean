import InputCacheFingerprint
import CacheEncode
import CacheBytes

/-! The first 112 bytes of what a patch has to know of an object: counts, hashes and places. -/
open Aeneas Aeneas.Std Result
namespace PatchHead
open CacheImage CacheFields CacheWrites CacheBytes bald_input_cache_fingerprint bald_input_cache_fingerprint.bald_input_cache_types.patch_header
set_option linter.unusedSimpArgs false

def bit (b : Bool) : Nat := if b then 1 else 0

/-- The tag of a target. -/
def tag : PatchArch → Nat
  | .X86_64 => 1 | .Aarch64 => 2 | .Riscv64 => 3 | .X86 => 4 | .Ppc64 => 5 | .S390x => 6

/-- `b` stores the header `h`. The mode has one more bit, which readers of the header leave alone. -/
structure Stores (b : Bytes) (h : PatchBlobHeader) : Prop where
  sections : num b 0 4 = h.section_count.val
  jobs : num b 4 4 = h.job_count.val
  shdr : num b 8 8 = h.shdr_hash.val
  strtab : num b 16 8 = h.strtab_hash.val
  mode : ∃ opaque_ : Bool, num b 24 1 = bit h.incremental + 2 * bit opaque_ + 4 * bit h.has_window_proofs
  target : num b 25 1 = bit h.has_dynsym + 2 * tag h.arch
  symtab : num b 26 2 = (h.symtab_idx : Std.U16).val
  sizes : num b 28 4 = h.symbol_size_count.val
  slots : num b 32 4 = h.symtab_slot_count.val
  symtabAt : num b 36 8 = h.out_symtab_off.val
  dynamic : num b 44 4 = h.dynsym_slot_count.val
  masked : num b 48 8 = h.masked_symtab_hash.val
  frames : num b 56 8 = h.eh_struct_hash.val
  frameSection : num b 64 4 = match h.eh_shndx with | none => 2 ^ 32 - 1 | some s => (s : Std.U32).val
  known : ∀ s, h.eh_shndx = some s → (s : Std.U32).val ≠ 2 ^ 32 - 1
  frameCount : num b 68 4 = h.fde_count.val
  dynsymAt : num b 72 8 = h.out_dynsym_off.val
  aggregate : num b 80 8 = h.aggregate_hash.val
  branches : num b 88 8 = h.branch_hash.val
  tls : num b 96 8 = h.tls_shape.val
  notes : num b 104 8 = h.notes.val

private theorem tag_inj {a b : PatchArch} (h : tag a = tag b) : a = b := by cases a <;> cases b <;> simp_all [tag]

/-- **The bytes store one header.** -/
theorem stores_unique {b : Bytes} {h k : PatchBlobHeader} (x : Stores b h) (y : Stores b k) : h = k := by
  have val : ∀ {t : UScalarTy} {a c : UScalar t}, a.val = c.val → a = c := UScalar.eq_of_val_eq
  obtain ⟨o,m⟩ := x.mode; obtain ⟨o',m'⟩ := y.mode
  have t := x.target.symm.trans y.target
  have bits : h.incremental = k.incremental ∧ h.has_window_proofs = k.has_window_proofs := by
    rw [m] at m'
    cases a : h.incremental <;> cases b : k.incremental <;> cases c : h.has_window_proofs <;> cases d : k.has_window_proofs <;> cases o <;> cases o' <;>
      simp_all [bit]
  have dyn : h.has_dynsym = k.has_dynsym ∧ tag h.arch = tag k.arch := by
    cases a : h.has_dynsym <;> cases b : k.has_dynsym <;> simp only [a,b,bit,Bool.false_eq_true,ite_true,ite_false] at t <;> first | omega | exact ⟨rfl,by omega⟩
  have eh : h.eh_shndx = k.eh_shndx := by
    have e := x.frameSection.symm.trans y.frameSection
    cases a : h.eh_shndx with
    | none => cases b : k.eh_shndx with
      | none => rfl
      | some s => rw [a,b] at e; exact absurd e.symm (y.known s b)
    | some s => cases b : k.eh_shndx with
      | none => rw [a,b] at e; exact absurd e (x.known s a)
      | some r => rw [a,b] at e; exact congrArg some (val e)
  have e1 := val (x.sections.symm.trans y.sections); have e2 := val (x.jobs.symm.trans y.jobs); have e3 := val (x.shdr.symm.trans y.shdr)
  have e4 := val (x.strtab.symm.trans y.strtab); have e5 := val (x.symtab.symm.trans y.symtab); have e6 := val (x.sizes.symm.trans y.sizes)
  have e7 := val (x.slots.symm.trans y.slots); have e8 := val (x.symtabAt.symm.trans y.symtabAt); have e9 := val (x.dynamic.symm.trans y.dynamic)
  have e10 := val (x.masked.symm.trans y.masked); have e11 := val (x.frames.symm.trans y.frames); have e12 := val (x.frameCount.symm.trans y.frameCount)
  have e13 := val (x.dynsymAt.symm.trans y.dynsymAt); have e14 := val (x.aggregate.symm.trans y.aggregate); have e15 := val (x.branches.symm.trans y.branches)
  have e16 := val (x.tls.symm.trans y.tls); have e17 := val (x.notes.symm.trans y.notes)
  have a := tag_inj dyn.2
  cases h; cases k
  simp only at *
  simp only [bits,dyn.1,eh,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,a]

/-! ### Reading -/

private theorem read16 (s : Slice Std.U8) (k : Std.Usize) (room : k.val + 2 ≤ s.val.length) :
    ∃ v, bald_binary_read.read_u16_le s k = ok (some v) ∧ v.val = num s.val k.val 2 := by
  have sum := Std.Usize.checked_add_bv_spec k 2#usize
  have cap : s.val.length ≤ Std.Usize.max := s.property
  cases h : Std.Usize.checked_add k 2#usize with
  | none => rw [h] at sum; have : Std.Usize.max < k.val + 2 := sum; omega
  | some e =>
    rw [h] at sum
    have is : e.val = k.val + 2 := sum.2.1
    have keep : e.val ≤ s.val.length := by omega
    obtain ⟨p,cut,pv⟩ := Stub.middle s k e (by omega) keep
    have pl : p.val = part s.val k.val 2 := by rw [pv,is,Nat.add_sub_cancel_left]; rfl
    obtain ⟨a,copy,same⟩ := Stub.array (n := 2#usize) p (by rw [pl]; exact part_length _ _ _ room)
    refine ⟨core.num.U16.from_le_bytes a,?_,by rw [Stub.word16,same,pl]; rfl⟩
    unfold bald_binary_read.read_u16_le bald_binary_read.slice bald_binary_read.range_end
    simp [lift,h,core.option.Option.filter,core.option.Try.branch,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
      bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,keep,core.slice.index.Slice.index,cut,copy,core.result.Result.ok]

private theorem mode_bits : ∀ v : BitVec 8, ((v &&& ~~~(1#8 ||| 2#8 ||| 4#8) = 0#8) ↔ v.toNat < 8) ∧ ((v &&& 1#8 = 0#8) ↔ v.toNat % 2 = 0) ∧
    ((v &&& 4#8 = 0#8) ↔ v.toNat / 4 % 2 = 0) := by decide

private theorem tags (v : Std.U8) : ∃ o, PatchArch.from_tag v = ok o ∧ ((∃ a, o = some a ∧ v.val = tag a) ∨ (o = none ∧ ∀ a, v.val ≠ tag a)) := by
  unfold PatchArch.from_tag
  split
  · exact ⟨_,rfl,.inl ⟨.X86_64,rfl,rfl⟩⟩
  · exact ⟨_,rfl,.inl ⟨.Aarch64,rfl,rfl⟩⟩
  · exact ⟨_,rfl,.inl ⟨.Riscv64,rfl,rfl⟩⟩
  · exact ⟨_,rfl,.inl ⟨.X86,rfl,rfl⟩⟩
  · exact ⟨_,rfl,.inl ⟨.Ppc64,rfl,rfl⟩⟩
  · exact ⟨_,rfl,.inl ⟨.S390x,rfl,rfl⟩⟩
  · rename_i h1 h2 h3 h4 h5 h6
    refine ⟨_,rfl,.inr ⟨rfl,fun a same => ?_⟩⟩
    have eq : ∀ k : Std.U8, v.val = k.val → v = k := fun k h => UScalar.eq_of_val_eq h
    cases a
    · exact h1 (eq 1#u8 same)
    · exact h2 (eq 2#u8 same)
    · exact h3 (eq 3#u8 same)
    · exact h4 (eq 4#u8 same)
    · exact h5 (eq 5#u8 same)
    · exact h6 (eq 6#u8 same)

private theorem byte_at (s : Slice Std.U8) (k : Std.Usize) (h : k.val < s.val.length) : ∃ v, Slice.index_usize s k = ok v ∧ v.val = num s.val k.val 1 := by
  obtain ⟨v,run,is⟩ := Straight.result (Slice.index_usize_spec s k h)
  refine ⟨v,run,?_⟩
  have : part s.val k.val 1 = [v] := by
    apply List.ext_getElem?
    intro i
    simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop]
    cases i with
    | zero => simp [is,h]
    | succ i => simp
  rw [num,this]; simp [Stub.unsigned]

private theorem half (v : Std.U8) : ∃ w, v >>> 1#i32 = ok w ∧ lift (Std.U8.wrapping_shr v (IScalar.hcast .U32 1#i32)) = ok w ∧ w.val = v.val / 2 := by
  have := Straight.shr v 1#i32 (by decide)
  refine ⟨_,this,congrArg ok rfl,?_⟩
  change (v.bv >>> 1).toNat = v.bv.toNat / 2
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

private theorem none_zero (a : Std.U8) : (a != 0#u8) = decide (a.bv ≠ 0#8) := by
  by_cases h : a = 0#u8
  · subst h; rfl
  · have : a.bv ≠ 0#8 := fun e => h ((UScalar.eq_equiv_bv_eq _ _).mpr e)
    simp [h,this]

/-- **The reader gives the header that the bytes store, and refuses all others.** -/
theorem header_decoded (d : Slice Std.U8) : ∃ o, PatchBlobHeader.decode d = ok o ∧
    ((∃ h, o = some h ∧ 112 ≤ d.val.length ∧ Stores (d.val.take 112) h) ∨ (o = none ∧ ¬ (112 ≤ d.val.length ∧ ∃ h, Stores (d.val.take 112) h))) := by
  unfold PatchBlobHeader.decode
  simp only [global_simps]
  by_cases long : 112 ≤ d.val.length
  swap
  · have cut : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) d ⟨112#usize⟩ = ok none := by
      simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get,long]
    exact ⟨none,by follow [↓known cut],.inr ⟨rfl,fun h => long h.1⟩⟩
  obtain ⟨b,cut,bv⟩ : ∃ r, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) d ⟨112#usize⟩ = ok (some r) ∧ r.val = d.val.take 112 :=
    ⟨.from (d.val.take 112) (by have := d.property; simp),by simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get,long],by simp⟩
  have len : b.val.length = 112 := by rw [bv,List.length_take]; omega
  rw [← bv]
  obtain ⟨m,rm,mv⟩ := byte_at b 24#usize (by rw [len]; decide)
  obtain ⟨f,rf,fv⟩ := byte_at b 25#usize (by rw [len]; decide)
  simp only [UScalar.ofNatCore_val_eq] at mv fv
  obtain ⟨b1,b2,b3⟩ := mode_bits m.bv
  have b1 : ((m &&& ~~~(1#u8 ||| 2#u8 ||| 4#u8)) != 0#u8) = decide (¬ m.val < 8) := by
    rw [none_zero]; exact decide_eq_decide.mpr (not_congr b1)
  have b2 : ((m &&& 1#u8) != 0#u8) = decide (¬ m.val % 2 = 0) := by rw [none_zero]; exact decide_eq_decide.mpr (not_congr b2)
  have b3 : ((m &&& 4#u8) != 0#u8) = decide (¬ m.val / 4 % 2 = 0) := by rw [none_zero]; exact decide_eq_decide.mpr (not_congr b3)
  have b4 : ((f &&& 1#u8) != 0#u8) = decide (¬ f.val % 2 = 0) := by rw [none_zero]; exact decide_eq_decide.mpr (not_congr (mode_bits f.bv).2.1)
  have small : ∀ b : Bool, bit b ≤ 1 := fun b => by cases b <;> decide
  by_cases plain : m.val < 8
  swap
  · refine ⟨none,?_,.inr ⟨rfl,fun ⟨_,h,st⟩ => ?_⟩⟩
    · follow [↓known cut,↓known rm,b1,plain,not_false_eq_true,decide_true,↓reduceIte]
    · obtain ⟨o,mode⟩ := st.mode
      have := small h.incremental; have := small o; have := small h.has_window_proofs; omega
  obtain ⟨w,rw_,wrap,wv⟩ := half f
  obtain ⟨o,rt,ot⟩ := tags w
  have four : ∀ k : Std.Usize, k.val + 4 ≤ 112 → bald_binary_read.read_u32_le b k = ok (some (w32 b k.val)) := fun k h => read32 b k (by omega)
  have eight : ∀ k : Std.Usize, k.val + 8 ≤ 112 → bald_binary_read.read_u64_le b k = ok (some (w64 b k.val)) := fun k h => read64 b k (by omega)
  have r0 := four 0#usize (by decide); have r4 := four 4#usize (by decide); have r8 := eight 8#usize (by decide); have r16 := eight 16#usize (by decide)
  rcases ot with ⟨a,rfl,av⟩ | ⟨rfl,no⟩
  swap
  · refine ⟨none,?_,.inr ⟨rfl,fun ⟨_,h,st⟩ => ?_⟩⟩
    · follow [↓known cut,↓known rm,b1,plain,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,↓known rf,↓known r0,↓known r4,↓known r8,↓known r16,↓known rw_,↓known wrap,↓known rt]
    · have := st.target; have := small h.has_dynsym
      exact no h.arch (by omega)
  obtain ⟨s,rs,sv⟩ := read16 b 26#usize (by rw [len]; decide)
  have r28 := four 28#usize (by decide); have r32 := four 32#usize (by decide); have r36 := eight 36#usize (by decide); have r44 := four 44#usize (by decide)
  have r48 := eight 48#usize (by decide); have r56 := eight 56#usize (by decide); have r64 := four 64#usize (by decide); have r68 := four 68#usize (by decide)
  have r72 := eight 72#usize (by decide); have r80 := eight 80#usize (by decide); have r88 := eight 88#usize (by decide); have r96 := eight 96#usize (by decide)
  have r104 := eight 104#usize (by decide)
  obtain ⟨eh,re,ev⟩ : ∃ eh : Option bald_input_types.SectionId, (match w32 b (64#usize : Std.Usize).val with
      | 4294967295#uscalar => ok none
      | _ => do let si ← bald_input_types.SectionId.from_u32 (w32 b (64#usize : Std.Usize).val); ok (some si)) = ok eh ∧
      (num b.val 64 4 = match eh with | none => 2 ^ 32 - 1 | some s => (s : Std.U32).val) ∧ ∀ s, eh = some s → (s : Std.U32).val ≠ 2 ^ 32 - 1 := by
    have v := w32_val b 64
    simp only [UScalar.ofNatCore_val_eq]
    split
    · rename_i e; rw [e] at v
      exact ⟨none,rfl,v.symm,fun _ h => by cases h⟩
    · rename_i e
      refine ⟨some (w32 b 64),by simp only [bald_input_types.SectionId.from_u32,bind_ok,bind_tc_ok],v.symm,fun s h => ?_⟩
      obtain rfl := Option.some.inj h
      exact fun same => e (UScalar.eq_of_val_eq same)
  have parity : ∀ x : Nat, bit (decide (¬ x % 2 = 0)) = x % 2 := fun x => by
    by_cases h : x % 2 = 0
    · simp [bit,h]
    · simp only [bit,h,not_false_eq_true,decide_true,ite_true]; omega
  let c : Nat → Std.Usize := fun k => UScalar.cast .Usize (w32 b k)
  refine ⟨some ⟨c 0,c 4,w64 b 8,w64 b 16,decide (¬ m.val % 2 = 0),decide (¬ m.val / 4 % 2 = 0),decide (¬ f.val % 2 = 0),a,s,c 28,c 32,w64 b 36,c 44,w64 b 48,w64 b 56,eh,c 68,
    w64 b 72,w64 b 80,w64 b 88,w64 b 96,w64 b 104⟩,?_,.inl ⟨_,rfl,long,{
    sections := ?_, jobs := ?_, shdr := ?_, strtab := ?_, mode := ⟨decide (¬ m.val / 2 % 2 = 0),?_⟩, target := ?_, symtab := ?_, sizes := ?_, slots := ?_, symtabAt := ?_, dynamic := ?_,
    masked := ?_, frames := ?_, frameSection := ?_, known := ?_, frameCount := ?_, dynsymAt := ?_, aggregate := ?_, branches := ?_, tls := ?_, notes := ?_ }⟩⟩
  · follow [↓known cut,↓known rm,b1,plain,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,↓known rf,↓known r0,↓known r4,↓known r8,↓known r16,↓known rw_,↓known wrap,↓known rt,↓known rs,
      ↓known r28,↓known r32,↓known r36,↓known r44,↓known r48,↓known r56,↓known r64,↓known re,↓known r68,↓known r72,↓known r80,↓known r88,↓known r96,↓known r104,b2,b3,b4]
    exact known re _
  all_goals simp only [c,count_val,w32_val,w64_val]
  · rw [← mv,parity,parity,parity]; omega
  · rw [← fv,parity,← av,wv]; omega
  · exact sv.symm
  · exact ev.1
  · exact ev.2

/-! ### Writing -/

/-- Counts of 32 bits, and a section index that is not the mark for none. -/
structure Small (h : PatchBlobHeader) : Prop where
  sections : h.section_count.val ≤ Std.U32.max
  jobs : h.job_count.val ≤ Std.U32.max
  sizes : h.symbol_size_count.val ≤ Std.U32.max
  slots : h.symtab_slot_count.val ≤ Std.U32.max
  dynamic : h.dynsym_slot_count.val ≤ Std.U32.max
  frames : h.fde_count.val ≤ Std.U32.max
  known : ∀ s, h.eh_shndx = some s → (s : Std.U32).val ≠ 2 ^ 32 - 1

private theorem little : (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false).ENDIAN = ok .Little := by
  simp [bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder,bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN]

def le16 (v : Std.U16) : Bytes := (core.num.U16.to_le_bytes v).val
private theorem le16_length (v : Std.U16) : (le16 v).length = 2 := by simp [le16]

private theorem store16 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U16) (room : k.val + 2 ≤ s.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) s k v = ok r ∧
      r.val = put s.val k.val (le16 v) := by
  obtain ⟨m,a,back,r,add,wadd,cut,copy,done,is⟩ := LeFields.store s (Array.to_slice (core.num.U16.to_le_bytes v)) k 2#usize (by simp) room
  refine ⟨r,?_,by rw [is]; simp [put,le16,Array.to_slice]⟩
  simp only [Array.to_slice] at copy done
  simp only [Bool.false_eq_true,↓reduceIte,bald_binary_read.endian.ByteOrder.put_at.default,little,global_simps,bind_ok,bind_tc_ok,add,wadd,lift,core.ops.index.IndexMutSlice,cut,
    U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.to_bytes,Array.Insts.CoreConvertAsRefSlice.as_ref,copy,done,uncurry]
private theorem store32 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ s.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) s k v = ok r ∧
      r.val = put s.val k.val (le32 v) := by
  obtain ⟨m,a,back,r,add,wadd,cut,copy,done,is⟩ := LeFields.store s (Array.to_slice (core.num.U32.to_le_bytes v)) k 4#usize (by simp) room
  refine ⟨r,?_,by rw [is]; simp [put,le32,Array.to_slice]⟩
  simp only [Array.to_slice] at copy done
  simp only [Bool.false_eq_true,↓reduceIte,bald_binary_read.endian.ByteOrder.put_at.default,little,global_simps,bind_ok,bind_tc_ok,add,wadd,lift,core.ops.index.IndexMutSlice,cut,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,Array.Insts.CoreConvertAsRefSlice.as_ref,copy,done,uncurry]
private theorem store64 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U64) (room : k.val + 8 ≤ s.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) s k v = ok r ∧
      r.val = put s.val k.val (le64 v) := by
  obtain ⟨m,a,back,r,add,wadd,cut,copy,done,is⟩ := LeFields.store s (Array.to_slice (core.num.U64.to_le_bytes v)) k 8#usize (by simp) room
  refine ⟨r,?_,by rw [is]; simp [put,le64,Array.to_slice]⟩
  simp only [Array.to_slice] at copy done
  simp only [Bool.false_eq_true,↓reduceIte,bald_binary_read.endian.ByteOrder.put_at.default,little,global_simps,bind_ok,bind_tc_ok,add,wadd,lift,core.ops.index.IndexMutSlice,cut,
    U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.to_bytes,Array.Insts.CoreConvertAsRefSlice.as_ref,copy,done,uncurry]

private theorem num_self16 (d : Bytes) (k : Nat) (v : Std.U16) (h : k + 2 ≤ d.length) : num (put d k (le16 v)) k 2 = v.val := by
  have := part_self d k (le16 v) (by rw [le16_length]; exact h)
  rw [le16_length] at this
  rw [num,this]; exact LeFields.value16 v
private theorem num_other16 (d : Bytes) (k : Nat) (v : Std.U16) (a n : Nat) (h : k + 2 ≤ d.length) (apart : a + n ≤ k ∨ k + 2 ≤ a) :
    num (put d k (le16 v)) a n = num d a n := by
  rw [num,part_other d k (le16 v) a n (by rw [le16_length]; exact h) (by rw [le16_length]; exact apart),num]
theorem num_self8 (d : Bytes) (k : Nat) (v : Std.U8) (h : k + 1 ≤ d.length) : num (put d k [v]) k 1 = v.val := by
  have := part_self d k [v] (by simpa using h)
  rw [num,show 1 = [v].length from rfl,this]; simp [Stub.unsigned]
theorem num_other8 (d : Bytes) (k : Nat) (v : Std.U8) (a n : Nat) (h : k + 1 ≤ d.length) (apart : a + n ≤ k ∨ k + 1 ≤ a) :
    num (put d k [v]) a n = num d a n := by
  rw [num,part_other d k [v] a n (by simpa using h) (by simpa using apart),num]

private theorem set_at {n : Std.Usize} (s : Std.Array Std.U8 n) (k : Std.Usize) (v : Std.U8) (room : k.val < n.val) : ∃ r, Array.update s k v = ok r ∧ r.val = put s.val k.val [v] := by
  have sl : s.val.length = n.val := s.property
  obtain ⟨r,run,is⟩ := Straight.result (Array.update_spec s k v (by simpa using room))
  refine ⟨r,run,?_⟩
  rw [is]
  apply List.ext_getElem?
  intro i
  rw [put_get _ _ _ (by simp only [List.length_singleton]; omega)]
  simp only [Std.Array.set_val_eq,List.getElem?_set,List.length_singleton]
  split_ifs with p q r <;> first | rfl | omega | simp_all

private theorem mode_byte : ∀ i p : Bool, ((UScalar.cast_fromBool .U8 i ||| if p then 4#u8 else 0#u8) : Std.U8).val = bit i + 4 * bit p := by
  intro i p; cases i <;> cases p <;> rfl

private theorem target_byte (d : Bool) (a : PatchArch) : ∃ w, (UScalar.cast .U8 (Aeneas.Std.Discriminant.read_discriminant a) : Std.U8) <<< 1#i32 = ok w ∧
    lift (Std.U8.wrapping_shl (UScalar.cast .U8 (Aeneas.Std.Discriminant.read_discriminant a) : Std.U8) (IScalar.hcast .U32 1#i32)) = ok w ∧
    (UScalar.cast_fromBool .U8 d ||| w : Std.U8).val = bit d + 2 * tag a := by
  cases a <;> cases d <;> exact ⟨_,rfl,rfl,rfl⟩

/-- **The writer stores the header.** -/
theorem header_encoded (h : PatchBlobHeader) (small : Small h) : ∃ b, PatchBlobHeader.encode h = ok b ∧ Stores b.val h := by
  obtain ⟨b1,s1,e1⟩ := set_at (Std.Array.repeat 112#usize 0#u8) 24#usize (UScalar.cast_fromBool .U8 h.incremental ||| if h.has_window_proofs then 4#u8 else 0#u8) (by decide)
  obtain ⟨w,s2,t0,wv⟩ := target_byte h.has_dynsym h.arch
  obtain ⟨b2,s3,e2⟩ := set_at b1 25#usize (UScalar.cast_fromBool .U8 h.has_dynsym ||| w) (by decide)
  obtain ⟨eh,s4,ev⟩ : ∃ eh : Std.U32, (match h.eh_shndx with | none => ok core.num.U32.MAX | some s => bald_input_types.SectionId.get s) = ok eh ∧
      eh.val = match h.eh_shndx with | none => 2 ^ 32 - 1 | some s => (s : Std.U32).val := by
    cases h.eh_shndx with
    | none => exact ⟨_,rfl,rfl⟩
    | some s => exact ⟨s,rfl,rfl⟩
  have pick : (if h.has_window_proofs = true then ok 4#u8 else ok 0#u8 : Result Std.U8) = ok (if h.has_window_proofs then 4#u8 else 0#u8) := by split <;> rfl
  have zl : (Std.Array.repeat 112#usize 0#u8).val.length = 112 := by simp
  have l1 : b1.val.length = 112 := b1.property
  have l2 : b2.to_slice.val.length = 112 := by simp
  have t2 : b2.to_slice.val = b2.val := by simp
  obtain ⟨d3,q3,x3⟩ := store32 b2.to_slice 0#usize (UScalar.cast .U32 h.section_count) (by rw [l2]; decide)
  have l3 : d3.val.length = 112 := by rw [x3,put_length,l2]
  obtain ⟨d4,q4,x4⟩ := store32 d3 4#usize (UScalar.cast .U32 h.job_count) (by rw [l3]; decide)
  have l4 : d4.val.length = 112 := by rw [x4,put_length,l3]
  obtain ⟨d5,q5,x5⟩ := store64 d4 8#usize (h.shdr_hash) (by rw [l4]; decide)
  have l5 : d5.val.length = 112 := by rw [x5,put_length,l4]
  obtain ⟨d6,q6,x6⟩ := store64 d5 16#usize (h.strtab_hash) (by rw [l5]; decide)
  have l6 : d6.val.length = 112 := by rw [x6,put_length,l5]
  obtain ⟨d7,q7,x7⟩ := store16 d6 26#usize (h.symtab_idx) (by rw [l6]; decide)
  have l7 : d7.val.length = 112 := by rw [x7,put_length,l6]
  obtain ⟨d8,q8,x8⟩ := store32 d7 28#usize (UScalar.cast .U32 h.symbol_size_count) (by rw [l7]; decide)
  have l8 : d8.val.length = 112 := by rw [x8,put_length,l7]
  obtain ⟨d9,q9,x9⟩ := store32 d8 32#usize (UScalar.cast .U32 h.symtab_slot_count) (by rw [l8]; decide)
  have l9 : d9.val.length = 112 := by rw [x9,put_length,l8]
  obtain ⟨d10,q10,x10⟩ := store64 d9 36#usize (h.out_symtab_off) (by rw [l9]; decide)
  have l10 : d10.val.length = 112 := by rw [x10,put_length,l9]
  obtain ⟨d11,q11,x11⟩ := store32 d10 44#usize (UScalar.cast .U32 h.dynsym_slot_count) (by rw [l10]; decide)
  have l11 : d11.val.length = 112 := by rw [x11,put_length,l10]
  obtain ⟨d12,q12,x12⟩ := store64 d11 48#usize (h.masked_symtab_hash) (by rw [l11]; decide)
  have l12 : d12.val.length = 112 := by rw [x12,put_length,l11]
  obtain ⟨d13,q13,x13⟩ := store64 d12 56#usize (h.eh_struct_hash) (by rw [l12]; decide)
  have l13 : d13.val.length = 112 := by rw [x13,put_length,l12]
  obtain ⟨d14,q14,x14⟩ := store32 d13 64#usize (eh) (by rw [l13]; decide)
  have l14 : d14.val.length = 112 := by rw [x14,put_length,l13]
  obtain ⟨d15,q15,x15⟩ := store32 d14 68#usize (UScalar.cast .U32 h.fde_count) (by rw [l14]; decide)
  have l15 : d15.val.length = 112 := by rw [x15,put_length,l14]
  obtain ⟨d16,q16,x16⟩ := store64 d15 72#usize (h.out_dynsym_off) (by rw [l15]; decide)
  have l16 : d16.val.length = 112 := by rw [x16,put_length,l15]
  obtain ⟨d17,q17,x17⟩ := store64 d16 80#usize (h.aggregate_hash) (by rw [l16]; decide)
  have l17 : d17.val.length = 112 := by rw [x17,put_length,l16]
  obtain ⟨d18,q18,x18⟩ := store64 d17 88#usize (h.branch_hash) (by rw [l17]; decide)
  have l18 : d18.val.length = 112 := by rw [x18,put_length,l17]
  obtain ⟨d19,q19,x19⟩ := store64 d18 96#usize (h.tls_shape) (by rw [l18]; decide)
  have l19 : d19.val.length = 112 := by rw [x19,put_length,l18]
  obtain ⟨d20,q20,x20⟩ := store64 d19 104#usize (h.notes) (by rw [l19]; decide)
  have l20 : d20.val.length = 112 := by rw [x20,put_length,l19]
  have back : (Std.Array.from_slice b2 d20).val = d20.val := Std.Array.from_slice_val _ _ l20
  refine ⟨Std.Array.from_slice b2 d20,?_,?_⟩
  · unfold PatchBlobHeader.encode
    simp only [global_simps]
    follow [↓known pick,↓known s1,↓known s2,↓known t0,↓known s3,↓known s4,Std.Array.to_slice_mut,↓known q3,↓known q4,↓known q5,↓known q6,↓known q7,↓known q8,↓known q9,↓known q10,↓known q11,↓known q12,↓known q13,↓known q14,↓known q15,↓known q16,↓known q17,↓known q18,↓known q19,↓known q20]
    refine (known s4 _).trans ?_
    follow [↓known q14,↓known q15,↓known q16,↓known q17,↓known q18,↓known q19,↓known q20]
  · rw [back]
    have m1 := mode_byte h.incremental h.has_window_proofs
    constructor
    case known => exact small.known
    case mode => refine ⟨false,?_⟩; simp (disch := first | (simp only [put_length,l1,l2,zl,t2]; decide) | decide) only [x20,x19,x18,x17,x16,x15,x14,x13,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,t2,e2,e1,UScalar.ofNatCore_val_eq,num_self8,num_other8,num_other16,num_other32,num_other64,m1]; simp [bit]
    all_goals simp (disch := first | (simp only [put_length,l1,l2,zl,t2]; decide) | decide) only [x20,x19,x18,x17,x16,x15,x14,x13,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,t2,e2,e1,UScalar.ofNatCore_val_eq,num_self8,num_self16,num_self32,num_self64,num_other8,num_other16,num_other32,num_other64,
      wv,ev,CacheEncode.cast32 small.sections,CacheEncode.cast32 small.jobs,CacheEncode.cast32 small.sizes,CacheEncode.cast32 small.slots,CacheEncode.cast32 small.dynamic,CacheEncode.cast32 small.frames]

#print axioms stores_unique
#print axioms header_decoded
#print axioms header_encoded
end PatchHead
