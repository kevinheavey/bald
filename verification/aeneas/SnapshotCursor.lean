import PeIncrOrderedState
import LeFields

/-! The reader of an incremental snapshot. Each step takes bytes from the front of what is left, or answers that they are not all there. -/
open Aeneas Aeneas.Std Result bald_pe_incr_ordered_state
namespace SnapshotCursor
set_option linter.unusedSimpArgs false

abbrev Cursor := bald_binary_read.Cursor

/-- The cursor is inside its bytes. -/
def Good (c : Cursor) : Prop := c.position.val ≤ c.bytes.val.length

/-- The bytes that it has not read. -/
def left (c : Cursor) : List Std.U8 := c.bytes.val.drop c.position.val

theorem left_length (c : Cursor) : (left c).length = c.bytes.val.length - c.position.val := by simp [left]

/-- `c'` is `c` after `n` more bytes. -/
def Moved (c c' : Cursor) (n : Nat) : Prop := Good c' ∧ left c' = (left c).drop n

/-- The little-endian bytes of a word. -/
def le32 (v : Std.U32) : List Std.U8 := (core.num.U32.to_le_bytes v).val
def le64 (v : Std.U64) : List Std.U8 := (core.num.U64.to_le_bytes v).val
def le128 (v : Std.U128) : List Std.U8 := (core.num.U128.to_le_bytes v).val

theorem le32_length (v : Std.U32) : (le32 v).length = 4 := by simp [le32]
theorem le64_length (v : Std.U64) : (le64 v).length = 8 := by simp [le64]
theorem le128_length (v : Std.U128) : (le128 v).length = 16 := by simp [le128]

/-- Numbers of one length are equal only if their bytes are. -/
theorem unsigned_inj : ∀ {a b : List Std.U8}, a.length = b.length → Stub.unsigned a = Stub.unsigned b → a = b := by
  intro a
  induction a with
  | nil => intro b len _; exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons x a ih =>
    intro b len same
    cases b with
    | nil => simp at len
    | cons y b =>
      have hx : x.val < 256 := x.bv.isLt
      have hy : y.val < 256 := y.bv.isLt
      simp only [Stub.unsigned] at same
      have : x = y := UScalar.eq_of_val_eq (by omega)
      rw [this,ih (by simpa using len) (by omega)]

theorem value128 (v : Std.U128) : Stub.unsigned (le128 v) = v.val := by
  unfold le128
  rw [show (core.num.U128.to_le_bytes v).val = v.bv.toLEBytes.map (@UScalar.mk .U8) by simp [core.num.U128.to_le_bytes]]
  exact LeFields.value (by decide) v.bv

theorem word64 (a : Std.Array Std.U8 8#usize) : (core.num.U64.from_le_bytes a).val = Stub.unsigned a.val := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 64).toNat = _
  rw [BitVec.toNat_cast,Stub.little]

theorem read32 (a : Std.Array Std.U8 4#usize) : le32 (core.num.U32.from_le_bytes a) = a.val := by
  refine unsigned_inj (by simp [le32]) ?_
  unfold le32
  rw [LeFields.value32,Stub.word32]
theorem read64 (a : Std.Array Std.U8 8#usize) : le64 (core.num.U64.from_le_bytes a) = a.val := by
  refine unsigned_inj (by simp [le64]) ?_
  unfold le64
  rw [LeFields.value64]
  exact word64 a
theorem read128 (a : Std.Array Std.U8 16#usize) : le128 (core.num.U128.from_le_bytes a) = a.val := by
  refine unsigned_inj (by simp [le128]) ?_
  rw [value128]
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 128).toNat = _
  rw [BitVec.toNat_cast,Stub.little]

private theorem slice_run (s : Slice Std.U8) (k n : Std.Usize) :
    ∃ o, bald_binary_read.slice s k n = ok o ∧
      if k.val + n.val ≤ s.val.length then ∃ p : Slice Std.U8, o = some p ∧ p.val = (s.val.drop k.val).take n.val else o = none := by
  have spec := Std.Usize.checked_add_bv_spec k n
  have cap : s.val.length ≤ Std.Usize.max := s.property
  unfold bald_binary_read.slice bald_binary_read.range_end
  cases h : Std.Usize.checked_add k n with
  | none =>
    rw [h] at spec
    refine ⟨none,?_,by rw [ite_eq_right (by dsimp only at spec; omega)]⟩
    simp only [lift,bind_ok,bind_tc_ok,core.option.Option.filter,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some e =>
    rw [h] at spec
    have is : e.val = k.val + n.val := spec.2.1
    by_cases room : k.val + n.val ≤ s.val.length
    · have keep : e.val ≤ s.val.length := by omega
      obtain ⟨part,cut,pv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨k,e⟩ s (by change k.val ≤ e.val; omega) (by change e.val ≤ s.val.length; omega))
      refine ⟨some part,?_,by rw [ite_eq_left room]; exact ⟨_,rfl,by rw [pv]; simp [List.slice,is]⟩⟩
      simp [lift,core.option.Option.filter,core.option.Try.branch,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,keep,cut]
    · refine ⟨none,?_,by rw [ite_eq_right room]⟩
      have drop : ¬ e.val ≤ s.val.length := by omega
      simp [lift,core.option.Option.filter,core.option.Try.branch,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,drop,core.option.FromResidual.from_residual]

/-- `take`. -/
theorem take_run (c : Cursor) (good : Good c) (n : Std.Usize) :
    ∃ o c', bald_cache_codec.Cursor.take c n = ok (o,c') ∧
      if n.val ≤ (left c).length then (∃ p : Slice Std.U8, o = some p ∧ p.val = (left c).take n.val) ∧ Moved c c' n.val else o = none := by
  obtain ⟨o,run,is⟩ := slice_run c.bytes c.position n
  have cap : c.bytes.val.length ≤ Std.Usize.max := c.bytes.property
  unfold Good at good
  by_cases room : c.position.val + n.val ≤ c.bytes.val.length
  · rw [ite_eq_left room] at is
    obtain ⟨p,rfl,pv⟩ := is
    obtain ⟨m,add,wadd,mv⟩ := Straight.plusSize c.position n (by omega)
    refine ⟨some p,⟨c.bytes,m⟩,?_,?_⟩
    · simp only [bald_cache_codec.Cursor.take,bald_binary_read.Cursor.take,run,bind_ok,bind_tc_ok,uncurry,lift,core.option.Try.branch,add,wadd]
    · rw [ite_eq_left (by rw [left_length]; omega)]
      exact ⟨⟨p,rfl,pv⟩,by change m.val ≤ c.bytes.val.length; omega,by simp only [left,mv,List.drop_drop]⟩
  · rw [ite_eq_right room] at is
    subst is
    refine ⟨none,c,?_,by rw [ite_eq_right (by rw [left_length]; omega)]⟩
    simp only [bald_cache_codec.Cursor.take,bald_binary_read.Cursor.take,run,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual]

/-- `array`. -/
theorem array_run (c : Cursor) (good : Good c) (n : Std.Usize) :
    ∃ o c', bald_cache_codec.Cursor.array n c = ok (o,c') ∧
      if n.val ≤ (left c).length then (∃ a : Std.Array Std.U8 n, o = some a ∧ a.val = (left c).take n.val) ∧ Moved c c' n.val else o = none := by
  obtain ⟨o,c',run,is⟩ := take_run c good n
  split_ifs at is ⊢ with room
  · obtain ⟨⟨p,rfl,pv⟩,moved⟩ := is
    have len : p.val.length = n.val := by rw [pv]; simp; omega
    refine ⟨some (.from p.val len),c',?_,⟨_,rfl,by simpa using pv⟩,moved⟩
    simp only [bald_cache_codec.Cursor.array,run,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch]
    simp [core.array.TryFromArrayCopySlice.try_from,Slice.length,len,core.result.Result.ok]
  · subst is
    exact ⟨none,c',by simp only [bald_cache_codec.Cursor.array,run,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩

/-- `num`: a 64-bit number that fits the address space. -/
theorem num_run (c : Cursor) (good : Good c) :
    ∃ o c', bald_cache_codec.Cursor.num c = ok (o,c') ∧
      if 8 ≤ (left c).length ∧ Stub.unsigned ((left c).take 8) ≤ Std.Usize.max then
        (∃ n : Std.Usize, o = some n ∧ n.val = Stub.unsigned ((left c).take 8)) ∧ Moved c c' 8 else o = none := by
  obtain ⟨o,run,is⟩ := slice_run c.bytes c.position 8#usize
  have cap : c.bytes.val.length ≤ Std.Usize.max := c.bytes.property
  unfold Good at good
  simp only [UScalar.ofNatCore_val_eq] at is
  by_cases room : c.position.val + 8 ≤ c.bytes.val.length
  · rw [ite_eq_left room] at is
    obtain ⟨p,rfl,pv⟩ := is
    have len : p.val.length = 8 := by rw [pv]; simp; omega
    obtain ⟨m,add,wadd,mv⟩ := Straight.plusSize c.position 8#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at mv
    have value : (core.num.U64.from_le_bytes (.from p.val (by rw [len]; rfl))).val = Stub.unsigned ((left c).take 8) := by rw [word64]; simp [pv,left]
    have word : bald_cache_codec.Cursor.word c = ok (some (core.num.U64.from_le_bytes (.from p.val (by rw [len]; rfl))),⟨c.bytes,m⟩) := by
      simp only [bald_cache_codec.Cursor.word,bald_binary_read.Cursor.read_u64_le,bald_binary_read.read_u64_le,run,bind_ok,bind_tc_ok,uncurry,lift,core.option.Try.branch,add,wadd]
      simp [core.array.TryFromArrayCopySlice.try_from,Slice.length,len,core.result.Result.ok]
    generalize core.num.U64.from_le_bytes (.from p.val (by rw [len]; rfl)) = v at value word
    have moved : Moved c ⟨c.bytes,m⟩ 8 := ⟨by change m.val ≤ c.bytes.val.length; omega,by simp only [left,mv,List.drop_drop]⟩
    have eight : 8 ≤ (left c).length := by rw [left_length]; omega
    by_cases fits : v.val ≤ Std.Usize.max
    · refine ⟨some (UScalar.cast .Usize v),⟨c.bytes,m⟩,?_,?_⟩
      · simp only [bald_cache_codec.Cursor.num,word,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from,core.num.tryFromUScalar]
        rw [ite_eq_left (show v.val ≤ UScalar.max .Usize by scalar_tac)]
        simp only [bind_ok,bind_tc_ok,core.result.Result.ok]
      · rw [ite_eq_left ⟨eight,by rw [← value]; exact fits⟩]
        exact ⟨⟨_,rfl,by rw [← value]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)⟩,moved⟩
    · refine ⟨none,⟨c.bytes,m⟩,?_,by rw [ite_eq_right (fun h => fits (by rw [value]; exact h.2))]⟩
      simp only [bald_cache_codec.Cursor.num,word,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from,core.num.tryFromUScalar]
      rw [ite_eq_right (show ¬ v.val ≤ UScalar.max .Usize by scalar_tac)]
      simp only [bind_ok,bind_tc_ok,core.result.Result.ok]
  · rw [ite_eq_right room] at is
    subst is
    refine ⟨none,c,?_,by rw [ite_eq_right (by rw [left_length]; omega)]⟩
    simp only [bald_cache_codec.Cursor.num,bald_cache_codec.Cursor.word,bald_binary_read.Cursor.read_u64_le,bald_binary_read.read_u64_le,run,bind_ok,bind_tc_ok,uncurry,
      core.option.Try.branch,core.option.FromResidual.from_residual]

private theorem left_max (c : Cursor) : (left c).length ≤ Std.Usize.max := by
  have := c.bytes.property
  rw [left_length]; exact (Nat.sub_le _ _).trans this

/-- `blob`: a number, then as many bytes. -/
theorem blob_run (c : Cursor) (good : Good c) :
    ∃ o c', bald_cache_codec.Cursor.blob c = ok (o,c') ∧
      if 8 + Stub.unsigned ((left c).take 8) ≤ (left c).length then
        (∃ p : Slice Std.U8, o = some p ∧ p.val = ((left c).drop 8).take (Stub.unsigned ((left c).take 8))) ∧ Moved c c' (8 + Stub.unsigned ((left c).take 8)) else o = none := by
  have most := left_max c
  obtain ⟨o,c1,run,is⟩ := num_run c good
  split_ifs at is with room
  · obtain ⟨⟨n,rfl,nv⟩,good1,l1⟩ := is
    obtain ⟨o,c2,run2,is2⟩ := take_run c1 good1 n
    refine ⟨o,c2,by simp only [bald_cache_codec.Cursor.blob,run,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,run2],?_⟩
    rw [l1,nv,List.length_drop] at is2
    by_cases all : 8 + Stub.unsigned ((left c).take 8) ≤ (left c).length
    · rw [ite_eq_left (by omega)] at is2
      rw [ite_eq_left all]
      exact ⟨is2.1,is2.2.1,by rw [is2.2.2,l1,List.drop_drop]⟩
    · rw [ite_eq_right (by omega)] at is2
      rw [ite_eq_right all]; exact is2
  · subst is
    exact ⟨none,c1,by simp only [bald_cache_codec.Cursor.blob,run,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],
      by rw [ite_eq_right (by omega)]⟩

/-- `count`: a number of records, of at least `width` bytes each, that the rest has room for. -/
theorem count_run (c : Cursor) (good : Good c) (width : Std.Usize) (pos : 0 < width.val) :
    ∃ o c', bald_cache_codec.Cursor.count width c = ok (o,c') ∧
      if 8 + Stub.unsigned ((left c).take 8) * width.val ≤ (left c).length then
        (∃ n : Std.Usize, o = some n ∧ n.val = Stub.unsigned ((left c).take 8)) ∧ Moved c c' 8 else o = none := by
  have most := left_max c
  have grow : Stub.unsigned ((left c).take 8) ≤ Stub.unsigned ((left c).take 8) * width.val := Nat.le_mul_of_pos_right _ pos
  obtain ⟨o,c1,run,is⟩ := num_run c good
  obtain ⟨nz,wv,body⟩ : ∃ nz : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner, nz.inner.val = width ∧
      bald_cache_codec.Cursor.count width c = bald_cache_codec.Cursor.bounded_count c nz := by
    have ne : width.val ≠ 0 := by omega
    refine ⟨⟨⟨width,ne⟩⟩,rfl,?_⟩
    simp [bald_cache_codec.Cursor.count,core.num.nonzero.NonZero.new,core.num.nonzero.ZeroablePrimitiveUsize,core.option.Option.expect,Result.ofOption,ne]
  rw [body]
  split_ifs at is with room
  · obtain ⟨⟨n,rfl,nv⟩,good1,l1⟩ := is
    have len1 : c1.bytes.val.length - c1.position.val = (left c).length - 8 := by rw [← left_length,l1,List.length_drop]
    obtain ⟨m,sub,wsub,mv⟩ := Straight.minusSize (Slice.len c1.bytes) c1.position good1
    have mv : m.val = (left c).length - 8 := by rw [mv]; exact len1
    obtain ⟨q,div,qv⟩ := UScalar.div_spec m (y := nz.inner.val) (by rw [wv]; omega)
    rw [wv] at qv
    have means : (n ≤ q) ↔ 8 + Stub.unsigned ((left c).take 8) * width.val ≤ (left c).length := by
      change n.val ≤ q.val ↔ _
      rw [qv,Nat.le_div_iff_mul_le pos,mv,nv]; omega
    refine ⟨if 8 + Stub.unsigned ((left c).take 8) * width.val ≤ (left c).length then some n else none,c1,?_,?_⟩
    · simp only [bald_cache_codec.Cursor.bounded_count,run,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,bald_cache_codec.Cursor.remaining_len,bald_binary_read.Cursor.remaining_len,
        sub,wsub,lift,Usize.Insts.CoreOpsArithDivNonZeroUsizeNonZeroUsizeInnerUsize.div,div,core.bool.Bool.then_some,means]
      split_ifs <;> simp_all
    · split_ifs with all
      · exact ⟨⟨n,rfl,nv⟩,good1,l1⟩
      · rfl
  · subst is
    exact ⟨none,c1,by simp only [bald_cache_codec.Cursor.bounded_count,run,bind_ok,bind_tc_ok,uncurry,core.option.Try.branch,core.option.FromResidual.from_residual],
      by rw [ite_eq_right (by omega)]⟩

end SnapshotCursor
