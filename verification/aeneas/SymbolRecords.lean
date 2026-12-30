import InputElf32
import LeFields
import Straight

/-! An ELF32 file stores a symbol in 16 bytes. Bald narrows its 64-bit record to that and refuses a value or size that does not
fit, except a negative offset of a thread-local symbol, which keeps its low 32 bits. Reading the 16 bytes gives the record
back. -/
open Aeneas Aeneas.Std Result
open bald_input_elf32
namespace SymbolRecords
open Stub

/-- What fits: a 32-bit size, and a 32-bit value or a thread-local offset of at least `-(2^32-1)`. -/
def Fits (s : bald_elf_abi.Sym) : Prop :=
  s.st_size.val < 2^32 ∧ (s.st_value.val < 2^32 ∨ s.st_info.val % 16 = 6 ∧ 2^64 - 2^32 < s.st_value.val)

private theorem word_exact (v : Std.U64) (field : Str) :
    ∃ r, bald_elf_abi.elf32_u32 v field = ok r ∧
      (v.val < 2^32 → ∃ x : Std.U32, r = .Ok x ∧ x.val = v.val) ∧ (¬ v.val < 2^32 → ∃ e, r = .Err e) := by
  have max : Std.U32.max = 2^32 - 1 := by scalar_tac
  obtain ⟨r,run,fine,far⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
  unfold bald_elf_abi.elf32_u32
  by_cases h : v.val < 2^32
  · obtain ⟨x,rfl,is⟩ := fine (by omega)
    exact ⟨.Ok x,by simp [run,core.result.Result.map_err],fun _ => ⟨x,rfl,is⟩,fun no => absurd h no⟩
  · obtain rfl := far (by omega)
    exact ⟨.Err ⟨field⟩,by simp [run,core.result.Result.map_err,bald_elf_abi.Elf32RangeError.new,
      bald_elf_abi.elf32_u32.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorElf32RangeError.call_once],
      fun yes => absurd yes h,fun _ => ⟨_,rfl⟩⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A symbol narrows exactly if it fits. Only the high half of a negative thread-local offset is lost. -/
theorem narrow_exact (s : bald_elf_abi.Sym) :
    ∃ r, bald_elf_abi.Sym32.Insts.CoreConvertTryFromShared0SymElf32RangeError.try_from s = ok r ∧
      (Fits s → ∃ v z : Std.U32, r = .Ok ⟨s.st_name,v,z,s.st_info,s.st_other,s.st_shndx⟩ ∧ v.val = s.st_value.val % 2^32 ∧
        z.val = s.st_size.val) ∧
      (¬ Fits s → ∃ e, r = .Err e) := by
  obtain ⟨rv,runV,fineV,farV⟩ := word_exact s.st_value (toStr "symbol value")
  obtain ⟨rz,runZ,fineZ,farZ⟩ := word_exact s.st_size (toStr "symbol size")
  have wrapV : (UScalar.cast .U32 s.st_value : Std.U32).val = s.st_value.val % 2^32 := UScalar.cast_val_eq _ _
  have kind : s.st_info &&& 15#u8 = 6#u8 ↔ s.st_info.val % 16 = 6 := by
    have : (s.st_info &&& 15#u8).val = s.st_info.val % 16 := by
      show (s.st_info.bv &&& 15#8).toNat = _
      rw [BitVec.toNat_and,show (15#8).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]; rfl
    rw [← this]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have ordinary : s.st_info.val % 16 ≠ 6 ∨ ¬ 2^64 - 2^32 < s.st_value.val → ∃ r, (do
      let r ← bald_elf_abi.elf32_u32 s.st_value (toStr "symbol value")
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← bald_elf_abi.elf32_u32 s.st_size (toStr "symbol size")
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok (⟨s.st_name,val,val1,s.st_info,s.st_other,s.st_shndx⟩ : bald_elf_abi.Sym32))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual bald_elf_abi.Sym32
            (core.convert.FromSame bald_elf_abi.Elf32RangeError) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual bald_elf_abi.Sym32
          (core.convert.FromSame bald_elf_abi.Elf32RangeError) residual) = ok r ∧
      (Fits s → ∃ v z : Std.U32, r = .Ok ⟨s.st_name,v,z,s.st_info,s.st_other,s.st_shndx⟩ ∧ v.val = s.st_value.val % 2^32 ∧
        z.val = s.st_size.val) ∧ (¬ Fits s → ∃ e, r = .Err e) := by
    intro plain
    by_cases a : s.st_value.val < 2^32
    · obtain ⟨v,rfl,isV⟩ := fineV a
      by_cases b : s.st_size.val < 2^32
      · obtain ⟨z,rfl,isZ⟩ := fineZ b
        exact ⟨.Ok ⟨s.st_name,v,z,s.st_info,s.st_other,s.st_shndx⟩,
          by simp [runV,runZ,core.result.Result.Insts.CoreOpsTry.branch],
          fun _ => ⟨v,z,rfl,by rw [isV,Nat.mod_eq_of_lt a],isZ⟩,fun no => absurd ⟨b,.inl a⟩ no⟩
      · obtain ⟨e,rfl⟩ := farZ b
        exact ⟨.Err e,by simp [runV,runZ,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],fun yes => absurd yes.1 b,fun _ => ⟨e,rfl⟩⟩
    · obtain ⟨e,rfl⟩ := farV a
      exact ⟨.Err e,by simp [runV,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        fun yes => yes.2.elim (fun h => absurd h a) (fun h => by omega),fun _ => ⟨e,rfl⟩⟩
  unfold bald_elf_abi.Sym32.Insts.CoreConvertTryFromShared0SymElf32RangeError.try_from
  simp only [lift,bind_ok]
  by_cases t : s.st_info.val % 16 = 6
  case neg => rw [ite_eq_right (fun h => t (kind.mp h))]; exact ordinary (.inl t)
  rw [ite_eq_left (kind.mpr t)]
  obtain ⟨lo,neg1,neg2,isLo⟩ : ∃ lo : Std.I64, (-. core.convert.num.FromI64U32.from core.num.U32.MAX) = ok lo ∧
      Std.I64.wrapping_neg (core.convert.num.FromI64U32.from core.num.U32.MAX) = lo ∧ lo.val = -(2^32 - 1) :=
    ⟨Std.I64.wrapping_neg (core.convert.num.FromI64U32.from core.num.U32.MAX),by rfl,rfl,by rfl⟩
  have signed : (UScalar.hcast .I64 s.st_value : Std.I64).val = if s.st_value.val < 2^63 then (s.st_value.val : Int) else s.st_value.val - 2^64 := by
    show (s.st_value.bv.setWidth 64).toInt = _
    rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_cond]
    show (if 2 * s.st_value.val < _ then _ else _) = _
    split <;> split <;> first | rfl | omega
  have range : core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
      ⟨lo,0#i64⟩ (UScalar.hcast .I64 s.st_value) = ok (decide (2^64 - 2^32 < s.st_value.val)) := by
    have top : s.st_value.val < 2^64 := s.st_value.bv.isLt
    have below : liftFun2 core.cmp.impls.PartialOrdI64.lt (UScalar.hcast .I64 s.st_value) 0#i64 =
        ok (decide ((UScalar.hcast .I64 s.st_value : Std.I64).val < 0)) := rfl
    simp only [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI64.le,isLo,bind_ok,below,signed]
    by_cases small : s.st_value.val < 2^63
    · simp only [small,ite_true]
      rw [decide_eq_false (show ¬ (s.st_value.val : Int) < 0 by omega),decide_eq_false (show ¬ 2^64 - 2^32 < s.st_value.val by omega)]
      split <;> rfl
    · simp only [small,ite_false]
      by_cases low : 2^64 - 2^32 < s.st_value.val
      · rw [decide_eq_true low,decide_eq_true (show -(2^32 - 1) ≤ (s.st_value.val : Int) - 2^64 by omega),
          decide_eq_true (show (s.st_value.val : Int) - 2^64 < 0 by omega)]; rfl
      · rw [decide_eq_false low,decide_eq_false (show ¬ -(2^32 - 1) ≤ (s.st_value.val : Int) - 2^64 by omega)]; rfl
  first
    | simp only [neg1,bind_ok,range,decide_eq_true_eq]
    | simp only [neg2,bind_ok,range,decide_eq_true_eq]
  by_cases low : 2^64 - 2^32 < s.st_value.val
  case neg => rw [ite_eq_right low]; exact ordinary (.inr low)
  rw [ite_eq_left low]
  by_cases b : s.st_size.val < 2^32
  · obtain ⟨z,rfl,isZ⟩ := fineZ b
    exact ⟨.Ok ⟨s.st_name,UScalar.cast .U32 s.st_value,z,s.st_info,s.st_other,s.st_shndx⟩,
      by simp [runZ,core.result.Result.Insts.CoreOpsTry.branch],
      fun _ => ⟨_,z,rfl,wrapV,isZ⟩,fun no => absurd ⟨b,.inr ⟨t,low⟩⟩ no⟩
  · obtain ⟨e,rfl⟩ := farZ b
    exact ⟨.Err e,by simp [runZ,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],fun yes => absurd yes.1 b,fun _ => ⟨e,rfl⟩⟩

private theorem cut (s : Slice Std.U8) (i n : Std.Usize) (fit : i.val + n.val ≤ s.val.length) :
    ∃ v, bald_binary_read.slice s i n = ok (some v) ∧ v.val = (s.val.drop i.val).take n.val := by
  have mx := s.property
  have add := Std.Usize.checked_add_bv_spec i n
  cases h : Std.Usize.checked_add i n with
  | none => rw [h] at add; simp at add; omega
  | some j =>
    rw [h] at add
    have eq : j.val = i.val + n.val := add.2.1
    simp [bald_binary_read.slice,bald_binary_read.range_end,lift,h,core.option.Option.filter,
      bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
      core.option.Try.branch,eq,fit,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,List.slice]

private theorem read32 (s : Slice Std.U8) (i : Std.Usize) (fit : i.val + 4 ≤ s.val.length) :
    ∃ v : Std.U32, u32_at false s i = ok (.Ok v) ∧ v.val = unsigned ((s.val.drop i.val).take 4) := by
  obtain ⟨v,run,val⟩ := cut s i 4#usize fit
  have len : v.length = (4#usize : Std.Usize).val := by rw [Slice.length,val]; simp; omega
  refine ⟨_,by simp only [u32_at,bald_binary_read.read_u32_le,run,bind_ok,core.option.Try.branch,
    core.array.TryFromArrayCopySlice.try_from,len,↓reduceDIte,core.result.Result.ok,lift,
    core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,ite_false]; rfl,?_⟩
  simp [word32,val]

private theorem read16 (s : Slice Std.U8) (i : Std.Usize) (fit : i.val + 2 ≤ s.val.length) :
    ∃ v : Std.U16, u16_at false i s = ok (.Ok v) ∧ v.val = unsigned ((s.val.drop i.val).take 2) := by
  obtain ⟨v,run,val⟩ := cut s i 2#usize fit
  have len : v.length = (2#usize : Std.Usize).val := by rw [Slice.length,val]; simp; omega
  refine ⟨_,by simp only [u16_at,bald_binary_read.read_u16_le,run,bind_ok,core.option.Try.branch,
    core.array.TryFromArrayCopySlice.try_from,len,↓reduceDIte,core.result.Result.ok,lift,
    core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,ite_false]; rfl,?_⟩
  simp [word16,val]

/-- The fields of a little-endian record, at the offsets that the ABI gives them. -/
theorem widened_exact (e : Array Std.U8 16#usize) :
    ∃ s, widened false e = ok (.Ok s) ∧ s.st_name.val = unsigned (e.val.take 4) ∧
      s.st_value.val = unsigned ((e.val.drop 4).take 4) ∧ s.st_size.val = unsigned ((e.val.drop 8).take 4) ∧
      s.st_info = e.val[12]'(by simp) ∧ s.st_other = e.val[13]'(by simp) ∧ s.st_shndx.val = unsigned ((e.val.drop 14).take 2) := by
  have size : (Array.to_slice e).val.length = 16 := by simp [Array.to_slice]
  have same : (Array.to_slice e).val = e.val := by simp [Array.to_slice]
  obtain ⟨a,run1,isA⟩ := read32 (Array.to_slice e) 0#usize (by rw [size]; decide)
  obtain ⟨b,run2,isB⟩ := read32 (Array.to_slice e) 4#usize (by rw [size]; decide)
  obtain ⟨c,run3,isC⟩ := read32 (Array.to_slice e) 8#usize (by rw [size]; decide)
  obtain ⟨d,run4,isD⟩ := read16 (Array.to_slice e) 14#usize (by rw [size]; decide)
  obtain ⟨x,run5,isX⟩ := Straight.result (Array.index_usize_spec e 12#usize (by simp))
  obtain ⟨y,run6,isY⟩ := Straight.result (Array.index_usize_spec e 13#usize (by simp))
  refine ⟨⟨a,x,y,d,UScalar.cast .U64 b,UScalar.cast .U64 c⟩,?_,by rw [isA,same]; rfl,?_,?_,isX,isY,by rw [isD,same]; rfl⟩
  · simp only [widened,lift,bind_ok,run1,run2,run3,run4,run5,run6,core.result.Result.Insts.CoreOpsTry.branch]
  · rw [show (UScalar.cast .U64 b : Std.U64).val = b.val by simp,isB,same]; rfl
  · rw [show (UScalar.cast .U64 c : Std.U64).val = c.val by simp,isC,same]; rfl

/-- The 16 bytes of a narrowed symbol, in the ABI's order. -/
def record (r : bald_elf_abi.Sym32) : List Std.U8 :=
  (core.num.U32.to_le_bytes r.st_name).val ++ (core.num.U32.to_le_bytes r.st_value).val ++ (core.num.U32.to_le_bytes r.st_size).val ++
    [r.st_info,r.st_other] ++ (core.num.U16.to_le_bytes r.st_shndx).val

/-- Whatever fits is read back as it was, with the high half of a negative thread-local offset cleared. -/
theorem read_back (s : bald_elf_abi.Sym) (fits : Fits s) :
    ∃ r, bald_elf_abi.Sym32.Insts.CoreConvertTryFromShared0SymElf32RangeError.try_from s = ok (.Ok r) ∧
      ∀ e : Array Std.U8 16#usize, e.val = record r → ∃ t, widened false e = ok (.Ok t) ∧
        t = { s with st_value := ⟨s.st_value.bv &&& 0xffffffff#64⟩ } := by
  obtain ⟨_,run,fine,_⟩ := narrow_exact s
  obtain ⟨v,z,rfl,isV,isZ⟩ := fine fits
  refine ⟨_,run,fun e is => ?_⟩
  obtain ⟨t,wide,a,b,c,d,f,g⟩ := widened_exact e
  refine ⟨t,wide,?_⟩
  have four (l : List Std.U8) (h : l.length = 4) : ∃ a b c d, l = [a,b,c,d] := by
    match l, h with
    | [a,b,c,d], _ => exact ⟨a,b,c,d,rfl⟩
  have two (l : List Std.U8) (h : l.length = 2) : ∃ a b, l = [a,b] := by
    match l, h with
    | [a,b], _ => exact ⟨a,b,rfl⟩
  have na := LeFields.value32 s.st_name
  have nb := LeFields.value32 v
  have nc := LeFields.value32 z
  have nd := LeFields.value16 s.st_shndx
  obtain ⟨a1,a2,a3,a4,ea⟩ := four (core.num.U32.to_le_bytes s.st_name).val (by simp)
  obtain ⟨b1,b2,b3,b4,eb⟩ := four (core.num.U32.to_le_bytes v).val (by simp)
  obtain ⟨c1,c2,c3,c4,ec⟩ := four (core.num.U32.to_le_bytes z).val (by simp)
  obtain ⟨d1,d2,ed⟩ := two (core.num.U16.to_le_bytes s.st_shndx).val (by simp)
  simp only [record,ea,eb,ec,ed] at is
  rw [ea] at na; rw [eb] at nb; rw [ec] at nc; rw [ed] at nd
  simp only [is] at a b c d f g
  obtain ⟨n1,n2,n3,n4,n5,n6⟩ := t
  have low : (s.st_value.bv &&& 0xffffffff#64).toNat = s.st_value.val % 2^32 := by
    rw [BitVec.toNat_and,show (0xffffffff#64).toNat = 2^32-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]; rfl
  simp only [bald_elf_abi.Sym.mk.injEq]
  exact ⟨UScalar.eq_of_val_eq (a.trans na),d,f,UScalar.eq_of_val_eq (g.trans nd),
    UScalar.eq_of_val_eq ((b.trans nb).trans (isV.trans low.symm)),UScalar.eq_of_val_eq ((c.trans nc).trans isZ)⟩


/-- A function at address 0x1000 with 16 bytes. -/
theorem function_back : ∃ r, bald_elf_abi.Sym32.Insts.CoreConvertTryFromShared0SymElf32RangeError.try_from ⟨5#u32,18#u8,0#u8,1#u16,0x1000#u64,16#u64⟩ = ok (.Ok r) ∧
    ∀ e : Array Std.U8 16#usize, e.val = record r → ∃ t, widened false e = ok (.Ok t) ∧ t.st_size.val = 16 := by
  obtain ⟨r,run,back⟩ := read_back ⟨5#u32,18#u8,0#u8,1#u16,0x1000#u64,16#u64⟩ (by simp [Fits])
  refine ⟨r,run,fun e is => ?_⟩
  obtain ⟨t,read,rfl⟩ := back e is
  exact ⟨_,read,by simp⟩

#print axioms narrow_exact
#print axioms widened_exact
#print axioms read_back
end SymbolRecords
