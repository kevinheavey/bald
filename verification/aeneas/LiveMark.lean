import GcMark
import Straight

/-! The atomic bit set of GC. Every word is shared, so that a call sees of it
only what it loads and what its read-modify-write finds: `Views` says which
answers the memory may give. A load may miss other threads' marks. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_state
open bald_input_types (InputSectionId)
namespace LiveMark
set_option linter.unusedSimpArgs false

/-- The place of a section in the bit set. -/
def place (live : Live) (s : InputSectionId) : Nat := (live.base.val[s.file.val]!).val + s.«section».val

/-- The section is one of its file's, and the bit set has a word for it. -/
structure Valid (live : Live) (s : InputSectionId) : Prop where
  file : s.file.val + 1 < live.base.val.length
  order : (live.base.val[s.file.val]!).val ≤ (live.base.val[s.file.val + 1]!).val
  own : place live s < (live.base.val[s.file.val + 1]!).val
  word : place live s / 64 < live.bits.val.length

/-- The answers of the memory: a load sees marks from `seen`, a read-modify-write exactly those in `now`. -/
structure Views (live : Live) (seen now : Set Nat) : Prop where
  load : ∀ i (h : i < live.bits.val.length), ∀ b < 64, live.bits.val[i].1.bv.getLsbD b = true ↔ 64 * i + b ∈ seen
  modify : ∀ i (h : i < live.bits.val.length), ∀ operand, ∀ b < 64,
    (live.bits.val[i].2 operand).bv.getLsbD b = true ↔ 64 * i + b ∈ now

private theorem located (live : Live) (s : InputSectionId) (h : Valid live s) :
    Live.word_and_bit live s = ok (live.bits.val[place live s / 64]'h.word,⟨1#64 <<< (place live s % 64)⟩) := by
  have at_file : s.file.val < live.base.val.length := by have := h.file; omega
  have order := h.order
  have own := h.own
  have word := h.word
  have size := live.base.property
  have index {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (h : i.val < v.val.length) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
    obtain ⟨_,run,rfl⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v i h)
    exact run
  have wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
  obtain ⟨next,next_ok,-,next_is⟩ := Straight.plusSize (UScalar.cast .Usize s.file) 1#usize
    (by rw [wide]; have := h.file; simp; omega)
  have next_is : next.val = s.file.val + 1 := by rw [next_is,wide]; rfl
  have first := index live.base (UScalar.cast .Usize s.file) (by rw [wide]; exact at_file)
  have second := index live.base next (by rw [next_is]; exact h.file)
  simp only [wide,next_is] at first second
  rw [getElem!_pos live.base.val s.file.val at_file] at order
  rw [getElem!_pos live.base.val (s.file.val + 1) h.file] at order own
  unfold place at own word ⊢
  simp only [getElem!_pos live.base.val s.file.val at_file] at own word ⊢
  obtain ⟨sections,sub_ok,-,sub_is⟩ := Straight.minus32 _ _ order
  obtain ⟨flat,add_ok,add_wraps,add_is⟩ := Straight.plus32 (live.base.val[s.file.val]'at_file) s.«section» (by
    have := (live.base.val[s.file.val + 1]'h.file).hBounds; scalar_tac)
  have down : (UScalar.cast .Usize flat : Std.Usize) >>> 6#i32 =
      ok (⟨(UScalar.cast .Usize flat : Std.Usize).bv >>> 6⟩ : Std.Usize) :=
    Straight.shr _ _ ⟨by decide,by change 6 < System.Platform.numBits; have := System.Platform.numBits_eq; omega⟩
  have down_is : (⟨(UScalar.cast .Usize flat : Std.Usize).bv >>> 6⟩ : Std.Usize).val = flat.val / 64 := by
    change ((UScalar.cast .Usize flat : Std.Usize).bv >>> 6).toNat = _
    refine (BitVec.toNat_ushiftRight _ _).trans ?_
    change (UScalar.cast .Usize flat : Std.Usize).val >>> 6 = _
    rw [wide,Nat.shiftRight_eq_div_pow]
  have third := index live.bits ⟨(UScalar.cast .Usize flat : Std.Usize).bv >>> 6⟩ (by rw [down_is,add_is]; exact word)
  have small : ((UScalar.cast .Usize flat : Std.Usize) &&& 63#usize).val = flat.val % 64 := by
    rw [UScalar.val_and,wide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have up : (1#u64 <<< ((UScalar.cast .Usize flat : Std.Usize) &&& 63#usize) : Result Std.U64) = ok ⟨1#64 <<< (flat.val % 64)⟩ := by
    change UScalar.shiftLeft 1#u64 _ = _
    simp only [UScalar.shiftLeft,small,UScalarTy.numBits,Nat.mod_lt _ (show 0 < 64 by decide),ite_true]
    rfl
  have down_wraps : Std.Usize.wrapping_shr (UScalar.cast .Usize flat) (IScalar.hcast .U32 6#i32) =
      ⟨(UScalar.cast .Usize flat : Std.Usize).bv >>> 6⟩ := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    change (UScalar.cast .Usize flat : Std.Usize).bv.ushiftRight ((IScalar.hcast .U32 6#i32 : Std.U32).val % System.Platform.numBits) = _
    have six : (IScalar.hcast .U32 6#i32 : Std.U32).val % System.Platform.numBits = 6 := by
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl
    rw [six]; rfl
  have up_wraps : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 ((UScalar.cast .Usize flat : Std.Usize) &&& 63#usize)) =
      ⟨1#64 <<< (flat.val % 64)⟩ := by
    have same : (UScalar.cast .U32 ((UScalar.cast .Usize flat : Std.Usize) &&& 63#usize) : Std.U32).val = flat.val % 64 := by
      rw [UScalar.cast_val_eq,small]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    rw [Straight.shlU64By _ _ (by rw [same]; exact Nat.mod_lt _ (by decide)),same]
    rfl
  have count : next < alloc.vec.Vec.len live.base := by have := h.file; scalar_tac
  have inside : s.«section» < sections := by scalar_tac
  unfold Live.word_and_bit
  simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,
    bald_input_types.FileId.index,bald_input_types.SectionId.get,bind_ok,next_ok,first,second,sub_ok,add_ok,add_wraps,lift,
    down,down_wraps,third,up,up_wraps,massert,count,inside,ite_true,down_is,add_is]

theorem bit_zero (w : Std.U64) (k : Nat) (h : k < 64) :
    (w &&& ⟨1#64 <<< k⟩ = 0#u64) ↔ w.bv.getLsbD k = false := by
  have bits : (w &&& ⟨1#64 <<< k⟩ = 0#u64) ↔ w.bv &&& 1#64 <<< k = 0#64 :=
    (UScalar.eq_equiv_bv_eq _ _)
  rw [bits]
  constructor
  · intro e
    have := congrArg (·.getLsbD k) e
    simpa [h] using this
  · intro e
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases same : i = k
    · subst same; simp [e]
    · simp [Nat.lt_iff_le_and_ne]; omega

private theorem split (n : Nat) : 64 * (n / 64) + n % 64 = n := Nat.div_add_mod n 64

theorem get_sees (live : Live) (s : InputSectionId) (h : Valid live s) (seen now : Set Nat) (v : Views live seen now) :
    ∃ b, Live.get live s = ok b ∧ (b = true ↔ place live s ∈ seen) := by
  have small := Nat.mod_lt (place live s) (by decide : 0 < 64)
  have sees := v.load _ h.word _ small
  rw [split] at sees
  refine ⟨_,by
    unfold Live.get
    refine (Straight.pass (located live s h) _).trans ?_
    simp only [uncurry,core.sync.atomic.AtomicU64Align8U64.load,lift,bind_ok]
    rfl,?_⟩
  rw [bne_iff_ne,ne_eq,bit_zero _ _ small,Bool.not_eq_false,sees]

/-- A call wins exactly if no call before its read-modify-write marked the section. -/
theorem mark_wins (live : Live) (s : InputSectionId) (h : Valid live s) (seen now : Set Nat) (v : Views live seen now)
    (later : seen ⊆ now) : ∃ b, Live.mark live s = ok b ∧ (b = true ↔ place live s ∉ now) := by
  have small := Nat.mod_lt (place live s) (by decide : 0 < 64)
  have sees := v.load _ h.word _ small
  have finds := v.modify _ h.word ⟨1#64 <<< (place live s % 64)⟩ _ small
  rw [split] at sees finds
  have zero := bit_zero (live.bits.val[place live s / 64]'h.word).1 _ small
  by_cases old : place live s ∈ seen
  · refine ⟨false,?_,by simp [later old]⟩
    unfold Live.mark
    refine (Straight.pass (located live s h) _).trans ?_
    have set := mt zero.mp (by rw [sees.mpr old]; decide)
    simp only [uncurry,core.sync.atomic.AtomicU64Align8U64.load,lift,bind_ok,bne_iff_ne,ne_eq,set,not_false_eq_true,ite_true]
  · refine ⟨_,by
      unfold Live.mark
      refine (Straight.pass (located live s h) _).trans ?_
      have clear := zero.mpr (by simpa using mt sees.mp old)
      simp only [uncurry,core.sync.atomic.AtomicU64Align8U64.load,core.sync.atomic.AtomicU64Align8U64.fetch_or,lift,bind_ok,
        clear,bne_self_eq_false,Bool.false_eq_true,ite_false]
      rfl,?_⟩
    rw [decide_eq_true_iff,bit_zero _ _ small,← finds,Bool.not_eq_true]

#print axioms get_sees
#print axioms mark_wins
end LiveMark
