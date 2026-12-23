import MergeEligibility
import Straight

/-! Which sections Bald divides into strings or constants. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_merge_eligibility
set_option linter.unusedSimpArgs false

/-- A section of whole read-only entries without relocations. The entries of a
string section end with a zero. The order of the section and its alignment
have to survive the division, too. -/
structure Mergeable (s : bald_elf_abi.Shdr) (data : List Std.U8) (relocated : Bool) : Prop where
  merge : s.sh_flags.val &&& 16 ≠ 0
  /-- Neither writable nor thread-local nor SHF_LINK_ORDER. -/
  plain : s.sh_flags.val &&& 0x481 = 0
  literal : relocated = false
  unit : 0 < s.sh_entsize.val ∧ s.sh_entsize.val < 2^32
  size : 0 < data.length ∧ data.length < 2^32 ∧ data.length % s.sh_entsize.val = 0
  power : ∃ k, max s.sh_addralign.val 1 = 2^k
  entries : if s.sh_flags.val &&& 32 = 0 then
      s.sh_entsize.val % max s.sh_addralign.val 1 = 0 ∨ max s.sh_addralign.val 1 % s.sh_entsize.val = 0
    else ∀ b ∈ data.drop (data.length - s.sh_entsize.val), b.val = 0

private theorem consts : (bald_elf_types.SHF_MERGE = ok 16#u64 ∧ bald_elf_types.SHF_STRINGS = ok 32#u64) ∧
    bald_elf_types.SHF_WRITE = ok 1#u64 ∧ bald_elf_types.SHF_TLS = ok 1024#u64 ∧ bald_elf_types.SHF_LINK_ORDER = ok 128#u64 := by
  unfold bald_elf_types.SHF_MERGE bald_elf_types.SHF_STRINGS bald_elf_types.SHF_WRITE bald_elf_types.SHF_TLS
    bald_elf_types.SHF_LINK_ORDER
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> rfl

private theorem word : 2^32 ≤ 2^UScalarTy.Usize.numBits :=
  Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h])

private theorem bits (x y : Std.U64) : (x &&& y = 0#u64) ↔ x.val &&& y.val = 0 := by
  rw [UScalar.eq_equiv,UScalar.val_and]; rfl

theorem mergeable_exact (s : bald_elf_abi.Shdr) (data : Slice Std.U8) (relocated : Bool) :
    ∃ b, is_mergeable s data relocated = ok b ∧ (b = true ↔ Mergeable s data.val relocated) := by
  unfold is_mergeable
  have mask : (1#u64 ||| 1024#u64 ||| 128#u64 : Std.U64) = 1153#u64 := by decide +kernel
  simp only [consts,lift,bind_ok,mask,bits,bne_iff_ne,Ne]
  have zero (x : Std.U64) : x = 0#u64 ↔ x.val = 0 := UScalar.eq_equiv ..
  by_cases merge : s.sh_flags.val &&& 16 = 0
  · exact ⟨false,by simp [merge],by simp only [Bool.false_eq_true,false_iff]; exact fun h => h.merge merge⟩
  rw [ite_eq_right (by exact merge)]
  by_cases plain : s.sh_flags.val &&& 1153 = 0
  swap
  · exact ⟨false,by simp [plain],by simp only [Bool.false_eq_true,false_iff]; exact fun h => plain h.plain⟩
  rw [ite_eq_right (by simpa using plain)]
  cases relocated with
  | true => exact ⟨false,by simp,by simp only [Bool.false_eq_true,false_iff]; exact fun h => by cases h.literal⟩
  | false =>
  simp only [Bool.false_eq_true,ite_false,zero]
  by_cases some_ : s.sh_entsize.val = 0
  · exact ⟨false,by simp [some_],by simp only [Bool.false_eq_true,false_iff]; exact fun h => by have := h.unit; omega⟩
  rw [ite_eq_right some_]
  have wide : (UScalar.cast .U64 core.num.U32.MAX).val = 2^32 - 1 := by
    rw [UScalar.cast_val_eq]; decide +kernel
  have widen : (UScalar.cast .Usize core.num.U32.MAX).val = 2^32 - 1 := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide +kernel) word)
  by_cases big : s.sh_entsize > UScalar.cast .U64 core.num.U32.MAX
  · refine ⟨false,by simp [big],iff_of_false (by simp) fun h => ?_⟩
    have := h.unit.2
    have big : (UScalar.cast .U64 core.num.U32.MAX).val < s.sh_entsize.val := big
    omega
  rw [ite_eq_right big]
  have big : s.sh_entsize.val < 2^32 := by
    have : ¬(UScalar.cast .U64 core.num.U32.MAX).val < s.sh_entsize.val := big
    omega
  simp only [core.slice.Slice.is_empty,bind_ok]
  have length : data.len.val = data.val.length := by simp
  by_cases empty : data.val.length = 0
  · refine ⟨false,?_,by simp only [Bool.false_eq_true,false_iff]; exact fun h => by have := h.size; omega⟩
    rw [ite_eq_left (by simpa [Slice.length] using empty)]
  rw [ite_eq_right (by simpa [Slice.length] using empty)]
  by_cases many : data.len > UScalar.cast .Usize core.num.U32.MAX
  · refine ⟨false,by simp [many],iff_of_false (by simp) fun h => ?_⟩
    have := h.size
    have many : (UScalar.cast .Usize core.num.U32.MAX).val < data.len.val := many
    omega
  rw [ite_eq_right many]
  have many : data.val.length < 2^32 := by
    have : ¬(UScalar.cast .Usize core.num.U32.MAX).val < data.len.val := many
    omega
  have top : (core.cmp.impls.OrdU64.max s.sh_addralign 1#u64).val = max s.sh_addralign.val 1 := by
    unfold core.cmp.impls.OrdU64.max
    split <;> simp_all; scalar_tac
  have power : (max s.sh_addralign.val 1).isPowerOfTwo ↔ ∃ k, max s.sh_addralign.val 1 = 2^k := Iff.rfl
  simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,bind_ok,top,decide_eq_true_eq]
  by_cases two : (max s.sh_addralign.val 1).isPowerOfTwo
  swap
  · exact ⟨false,by simp [two],by simp only [Bool.false_eq_true,false_iff]; exact fun h => two h.power⟩
  rw [ite_eq_left (by simpa using two)]
  have narrow : (UScalar.cast .Usize s.sh_entsize).val = s.sh_entsize.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le big word)
  have same : (UScalar.cast .U64 data.len).val = data.val.length := by
    rw [UScalar.cast_val_eq,length]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le many (by decide))
  simp only [core.num.Usize.is_multiple_of,core.num.U64.is_multiple_of,UScalar.is_multiple_of,bind_ok,top,narrow,same,
    length,beq_iff_eq]
  by_cases strings : s.sh_flags.val &&& 32 = 0
  · rw [ite_eq_right (by simpa using strings)]
    by_cases whole : data.val.length % s.sh_entsize.val = 0
    swap
    · exact ⟨false,by simp [whole],by simp only [Bool.false_eq_true,false_iff]; exact fun h => whole h.size.2.2⟩
    rw [ite_eq_left whole]
    refine ⟨decide (s.sh_entsize.val % max s.sh_addralign.val 1 = 0 ∨ max s.sh_addralign.val 1 % s.sh_entsize.val = 0),?_,?_⟩
    · by_cases first : s.sh_entsize.val % max s.sh_addralign.val 1 = 0
      · simp [first]
      · simp [first]; rfl
    · rw [decide_eq_true_iff]
      exact ⟨fun h => ⟨merge,plain,rfl,⟨Nat.pos_of_ne_zero some_,big⟩,⟨Nat.pos_of_ne_zero empty,many,whole⟩,two,by rw [ite_eq_left strings]; exact h⟩,
        fun h => by have := h.entries; rwa [ite_eq_left strings] at this⟩
  · rw [ite_eq_left (by simpa using strings)]
    by_cases whole : data.val.length % s.sh_entsize.val = 0
    swap
    · exact ⟨false,by simp [whole],by simp only [Bool.false_eq_true,false_iff]; exact fun h => whole h.size.2.2⟩
    rw [ite_eq_left whole]
    have fits : s.sh_entsize.val ≤ data.val.length := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero whole)
    obtain ⟨start,sub,wrap,at_⟩ := Straight.minusSize data.len (UScalar.cast .Usize s.sh_entsize) (by omega)
    rw [length,narrow] at at_
    have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) data { start } =
        ok (data.drop start) := by
      change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _
      unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
      exact ite_eq_left (by simp only [Slice.length]; omega)
    have call (x : Std.U8) : is_mergeable.closure.Insts.CoreOpsFunctionFnMutTupleShared2U8Bool.call_mut () x =
        ok (decide (x.val = 0),()) := by
      unfold is_mergeable.closure.Insts.CoreOpsFunctionFnMutTupleShared2U8Bool.call_mut
      simp [UScalar.eq_equiv]
    have all := core.slice.iter.IteratorSliceIter.all_eq is_mergeable.closure.Insts.CoreOpsFunctionFnMutTupleShared2U8Bool ()
      (fun x => decide (x.val = 0)) call (data.drop start) 0
    simp only [sub,wrap,cut,bind_ok,core.slice.Slice.iter,all]
    refine ⟨_,rfl,?_⟩
    have rest : (data.drop start).val = data.val.drop (data.val.length - s.sh_entsize.val) := by rw [← at_]; simp [Slice.drop]
    simp only [List.drop_zero,rest,List.all_eq_true,decide_eq_true_eq]
    exact ⟨fun h => ⟨merge,plain,rfl,⟨Nat.pos_of_ne_zero some_,big⟩,⟨Nat.pos_of_ne_zero empty,many,whole⟩,two,
      by rw [ite_eq_right strings]; exact h⟩,fun h => by have := h.entries; rwa [ite_eq_right strings] at this⟩

#print axioms mergeable_exact
end bald_merge_eligibility
