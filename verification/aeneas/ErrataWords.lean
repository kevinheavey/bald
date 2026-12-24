import Aarch64Errata
import LeFields

/-! Instruction words, and the decoders that say which sequences an erratum affects. -/
open Aeneas Aeneas.Std Result bald_aarch64_errata
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace ErrataWords

abbrev Bytes := List Std.U8

/-- The instruction at this offset. -/
def read (l : Bytes) (k : Nat) : Std.U32 := ⟨BitVec.ofNat 32 (LeFields.word l k)⟩

theorem unsigned_lt (l : Bytes) : Stub.unsigned l < 256 ^ l.length := by
  induction l with
  | nil => simp [Stub.unsigned]
  | cons b t ih =>
    have := b.hBounds
    rw [Stub.unsigned,List.length_cons,Nat.pow_succ]
    have : b.val < 256 := b.bv.isLt
    omega

theorem word_lt (l : Bytes) (k : Nat) : LeFields.word l k < 2 ^ 32 := by
  have := unsigned_lt ((l.drop k).take 4)
  have := Nat.pow_le_pow_right (n := 256) (by decide) (List.length_take_le 4 (l.drop k))
  unfold LeFields.word
  omega

theorem read_val (l : Bytes) (k : Nat) : (read l k).val = LeFields.word l k := Nat.mod_eq_of_lt (word_lt l k)

theorem read_of {l : Bytes} {k : Nat} {v : Std.U32} (h : LeFields.word l k = v.val) : read l k = v :=
  UScalar.eq_of_val_eq ((read_val l k).trans h)

/-- The Rust reader gives it. -/
theorem word_exact (bytes : Slice Std.U8) (k : Std.Usize) (room : k.val + 4 ≤ bytes.val.length) : word bytes k = ok (read bytes.val k.val) := by
  have top := bytes.property
  obtain ⟨n,add,wadd,is⟩ := Straight.plusSize k 4#usize (by change k.val + 4 ≤ _; omega)
  have is : n.val = k.val + 4 := is
  obtain ⟨s,cut,same⟩ := Stub.middle bytes k n (by omega) (by omega)
  obtain ⟨a,copy,same'⟩ := Stub.four s (by rw [same]; simp; omega)
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes ⟨k,n⟩ = ok s := cut
  have value : core.num.U32.from_le_bytes a = read bytes.val k.val := UScalar.eq_of_val_eq (by
    rw [read_val,Stub.word32,same',same,LeFields.word,show n.val - k.val = 4 by omega])
  unfold word
  simp only [bald_binary_read.endian.ByteOrder.get_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,bind_ok,add,wadd,lift,cut,
    core.convert.TryInto.Blanket.try_into,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError,copy,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes,value]

/-- What a decoder that never fails says. -/
def yes (r : Result Bool) : Bool :=
  match r.match with
  | .ok b => b
  | _ => false

/-- This always gives a value. -/
def Total {T : Type} (r : Result T) : Prop := ∃ v, r = ok v

theorem Total.yes {r : Result Bool} (h : Total r) : r = ok (yes r) := by obtain ⟨v,rfl⟩ := h; simp [ErrataWords.yes]

theorem Total.bind {S T : Type} {r : Result S} {f : S → Result T} (h : Total r) (g : ∀ v, r = ok v → Total (f v)) : Total (r >>= f) := by
  obtain ⟨v,rfl⟩ := h
  rw [Straight.pass rfl f]
  exact g v rfl

theorem Total.ite {T : Type} {p : Prop} [Decidable p] {x y : Result T} (a : Total x) (b : Total y) : Total (if p then x else y) := by
  by_cases h : p
  · rwa [ite_eq_left h]
  · rwa [ite_eq_right h]

macro "total" : tactic => `(tactic| repeat' first
  | exact ⟨_,rfl⟩
  | exact ⟨_,Straight.shr _ _ (by decide)⟩
  | assumption
  | (apply Total.bind; swap; intro _ _)
  | apply Total.ite
  | split)

/-- An ADRP, a load or store that leaves its register alone, and a load or store through that register: Cortex-A53 erratum 843419. -/
def addressed (adrp second last : Std.U32) : Bool := yes (is_843419_sequence adrp second last)

/-- A memory operation and a 64-bit multiply-accumulate that does not use what it loads: Cortex-A53 erratum 835769. -/
def multiplied (memory multiply : Std.U32) : Bool := yes (is_835769_sequence memory multiply)

def branches (w : Std.U32) : Bool := yes (is_branch w)

theorem branches_exact (w : Std.U32) : is_branch w = ok (branches w) := by
  refine Total.yes ?_
  unfold is_branch
  total

private theorem writes (w r : Std.U32) : Total (writes_register w r) := by
  simp only [writes_register,is_v8_load,has_writeback,rn,rt,is_load_store_exclusive,is_load_literal,is_load_exclusive,is_unsigned_immediate,is_single_register,
    is_unscaled,is_immediate_post,is_unprivileged,is_immediate_pre,is_register_offset,is_stp_post,is_stp_offset,is_stp_pre,is_st1_multiple,is_st1_multiple_post,
    is_st1_single,is_st1_single_post,is_st1_multiple_opcode,is_st1_single_opcode]
  total

theorem addressed_exact (a b c : Std.U32) : is_843419_sequence a b c = ok (addressed a b c) := by
  refine Total.yes ?_
  simp only [is_843419_sequence,is_adrp,is_load_store_class,is_load_store_exclusive,is_load_literal,is_stp,is_stnp,is_st1,is_unsigned_immediate,rn,rt,
    is_stp_post,is_stp_offset,is_stp_pre,is_st1_multiple,is_st1_multiple_post,is_st1_single,is_st1_single_post,is_st1_multiple_opcode,is_st1_single_opcode]
  repeat' first
    | exact writes _ _
    | exact ⟨_,rfl⟩
    | exact ⟨_,Straight.shr _ _ (by decide)⟩
    | (apply Total.bind; swap; intro _ _)
    | apply Total.ite
    | split

private theorem bit (w n : Std.U32) (h : n.val < 32) : ∃ b, memory_operation.closure.Insts.CoreOpsFunctionFnTupleU32U32.call w n = ok b ∧ b.val ≤ 1 := by
  have low (y : Std.U32) : (y &&& 1#u32).val ≤ 1 := by rw [UScalar.val_and]; exact Nat.and_le_right
  have run := Straight.shrBy w n h
  unfold memory_operation.closure.Insts.CoreOpsFunctionFnTupleU32U32.call
  first
    | (simp only [run,bind_ok,bind_tc_ok]; exact ⟨_,rfl,low _⟩)
    | (simp only [lift,bind_ok,bind_tc_ok]; exact ⟨_,rfl,low _⟩)

private theorem register (w : Std.U32) : ∃ r, rt w = ok r ∧ r.val ≤ 31 := by
  refine ⟨w &&& 31#u32,by simp only [rt,lift,bind_ok,bind_tc_ok],?_⟩
  rw [UScalar.val_and]
  exact Nat.and_le_right

private theorem next (r k : Std.U32) (h : r.val ≤ 31) (small : k.val ≤ 3) : Total (r + k) := by
  obtain ⟨z,run,_⟩ := Straight.plus32 r k (by have : Std.U32.max = 2 ^ 32 - 1 := by simp [Std.U32.max,Std.U32.numBits]
                                              omega)
  exact ⟨z,run⟩

private theorem operation (w : Std.U32) : Total (memory_operation w) := by
  obtain ⟨r,run,small⟩ := register w
  obtain ⟨b21,run21,small21⟩ := bit w 21#u32 (by decide)
  obtain ⟨b22,run22,_⟩ := bit w 22#u32 (by decide)
  obtain ⟨b26,run26,_⟩ := bit w 26#u32 (by decide)
  have one := next r 1#u32 small (by decide)
  have two := next r 2#u32 small (by decide)
  have three := next r 3#u32 small (by decide)
  have more := next r b21 small (by omega)
  have other : Total (do
      let v ← if b21 = 0#u32 then ok 2#u32 else ok 3#u32
      r + v) := by
    by_cases h : b21 = 0#u32
    · simpa [h] using two
    · simpa [h] using three
  simp only [memory_operation,is_load_store_class,run,run21,run22,run26,bind_ok,bind_tc_ok]
  total

theorem multiplied_exact (a b : Std.U32) : is_835769_sequence a b = ok (multiplied a b) := by
  refine Total.yes ?_
  have := operation a
  simp only [is_835769_sequence,is_multiply_accumulate,rn,is_835769_sequence.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call]
  total

/-- The last byte of an affected multiply. -/
theorem multiplied_top {a b : Std.U32} (h : multiplied a b = true) : b.val / 16777216 = 0x9b := by
  have run := multiplied_exact a b
  rw [h] at run
  by_contra no
  have not_ : ¬ b &&& 4278190080#u32 = 2600468480#u32 := by
    intro e
    have e : b.bv &&& 0xff000000#32 = 0x9b000000#32 := congrArg UScalar.bv e
    have f : b.bv >>> 24 = 0x9b#32 := by
      have : b.bv >>> 24 = (b.bv &&& 0xff000000#32) >>> 24 := by
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        interval_cases k <;> simp
      rw [this,e]; rfl
    have := congrArg BitVec.toNat f
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at this
    exact no this
  simp [is_835769_sequence,is_multiply_accumulate,not_,lift] at run

end ErrataWords
