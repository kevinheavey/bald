import ElfHash
import DynIndexMir
import Straight

/-! Identify the byte-at-a-time and four-byte Rust updates, including the
NUL test on a little-endian word. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_hash

namespace Relr.Dynamic.Index.Extracted
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
open Mir

abbrev Block := Array Std.U8 4#usize
abbrev bytes (xs : List Std.U8) : List Mir.Byte := xs.map UScalar.bv

theorem nextItem {α : Type} (s : Slice α) (i : Nat) (x : α) (xs : List α)
    (eq : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some x, ⟨s, i+1⟩) := by
  have lt : i < s.val.length := by
    have := congrArg List.length eq
    simp at this
    omega
  have get : s.val[i] = x := by
    have h : s.val[i]? = some x := by rw [← List.head?_drop, eq]; rfl
    simpa [lt] using h
  simp [core.slice.iter.IteratorSliceIter.next, lt]
  exact get

theorem exhausted {α : Type} (s : Slice α) (i : Nat) (eq : s.val.drop i = []) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr (List.drop_eq_nil_iff.mp eq)]

theorem update (h : Std.U32) (x : Std.U8) :
    (core.num.U32.wrapping_add (core.num.U32.wrapping_mul h 33#u32)
      (core.convert.num.FromU32U8.from x)).val = one h.val x.bv := by
  have eq : (core.convert.num.FromU32U8.from x).val = x.val := by
    change (BitVec.setWidth 32 x.bv).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    rfl
  simp only [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, eq, UScalar.size_def]
  rfl

theorem tailLoop (s : Slice Std.U8) (i : Nat) (h : Std.U32)
    (xs : List Std.U8) (eq : s.val.drop i = xs) :
    gnu_hash_tail_loop ⟨s,i⟩ h ⦃ r => r.val = Mir.tail h.val (bytes xs) ⦄ := by
  induction xs generalizing i h with
  | nil =>
    unfold gnu_hash_tail_loop
    rw [loop.eq_1]
    simp [gnu_hash_tail_loop.body, exhausted s i eq, bytes, Mir.tail]
  | cons x xs ih =>
    have rest : s.val.drop (i+1) = xs := by rw [← List.drop_drop, eq]; rfl
    unfold gnu_hash_tail_loop
    rw [loop.eq_1]
    simp only [gnu_hash_tail_loop.body, nextItem s i x xs eq, bind_ok, bytes, List.map_cons, Mir.tail]
    by_cases zero : x = 0#u8
    · simp [zero]
    · have nz : x.bv ≠ 0#8 := fun e => zero (Std.U8.bv_eq_imp_eq _ _ e)
      simp [zero, lift]
      rw [ite_eq_right nz]
      specialize ih (i+1) (core.num.U32.wrapping_add (core.num.U32.wrapping_mul h 33#u32)
        (core.convert.num.FromU32U8.from x)) rest
      rw [update] at ih
      simpa [gnu_hash_tail_loop, gnu_hash_tail_loop.body, lift, bytes] using ih

theorem tailExact (s : Slice Std.U8) (h : Std.U32) :
    gnu_hash_tail h s ⦃ r => r.val = Mir.tail h.val (bytes s.val) ⦄ := by
  simpa [gnu_hash_tail, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    using tailLoop s 0 h s.val rfl

theorem plainTail (s : Slice Std.U8) (i : Nat) (h : Std.U32)
    (xs : List Std.U8) (eq : s.val.drop i = xs) :
    gnu_hash_loop1 ⟨s,i⟩ h ⦃ r => r.val = (bytes xs).foldl one h.val ⦄ := by
  induction xs generalizing i h with
  | nil =>
    unfold gnu_hash_loop1
    rw [loop.eq_1]
    simp [gnu_hash_loop1.body, exhausted s i eq, bytes]
  | cons x xs ih =>
    have rest : s.val.drop (i+1) = xs := by rw [← List.drop_drop, eq]; rfl
    unfold gnu_hash_loop1
    rw [loop.eq_1]
    simp [gnu_hash_loop1.body, nextItem s i x xs eq, bytes, lift]
    have e : (core.num.U32.wrapping_add (core.num.U32.wrapping_mul h 33#u32)
        (UScalar.cast .U32 x)).val = one h.val x.bv := by
      simp only [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, UScalar.size_def]
      have ex : (UScalar.cast .U32 x).val = x.val := core.convert.num.FromU32U8.from_val_eq x
      rw [ex]
      rfl
    specialize ih (i+1) (core.num.U32.wrapping_add (core.num.U32.wrapping_mul h 33#u32)
      (UScalar.cast .U32 x)) rest
    rw [e] at ih
    simpa [gnu_hash_loop1, gnu_hash_loop1.body, lift, bytes] using ih

private theorem indices (q : Block) (a b c d : Std.U8) (eq : q.val = [a,b,c,d]) :
    q.index_usize 0#usize = ok a ∧ q.index_usize 1#usize = ok b ∧
    q.index_usize 2#usize = ok c ∧ q.index_usize 3#usize = ok d := by
  simp [Array.index_usize, eq]

theorem quad (s : Slice Block) (i : Nat) (q : Block) (qs : List Block)
    (h : Std.U32) (a b c d : Std.U8) (eq : s.val.drop i = q :: qs)
    (hv : q.val = [a,b,c,d]) :
    gnu_hash_loop0.body ⟨s,i⟩ h ⦃ out => ∃ y : Std.U32, out = cont (⟨s,i+1⟩,y) ∧
      y.val = four h.val a.bv b.bv c.bv d.bv ⦄ := by
  obtain ⟨a0,b1,c2,d3⟩ := indices q a b c d hv
  have wide (x : Std.U8) : (core.convert.num.FromU32U8.from x).val = x.val := core.convert.num.FromU32U8.from_val_eq x
  have small (x : Std.U8) : x.val < 256 := x.hBounds
  have := small a; have := small b; have := small c; have := small d
  obtain ⟨i1,m1,n1,v1⟩ := Straight.times32 (core.convert.num.FromU32U8.from a) 33#u32 (by rw [wide]; scalar_tac)
  obtain ⟨first,m2,n2,v2⟩ := Straight.plus32 i1 (core.convert.num.FromU32U8.from b) (by rw [v1,wide,wide]; scalar_tac)
  obtain ⟨i4,m3,n3,v3⟩ := Straight.times32 (core.convert.num.FromU32U8.from c) 33#u32 (by rw [wide]; scalar_tac)
  obtain ⟨second,m4,n4,v4⟩ := Straight.plus32 i4 (core.convert.num.FromU32U8.from d) (by rw [v3,wide,wide]; scalar_tac)
  rw [v1,wide,wide] at v2
  rw [v3,wide,wide] at v4
  change first.val = a.val*33+b.val at v2
  change second.val = c.val*33+d.val at v4
  obtain ⟨i7,m5,n5,v5⟩ := Straight.times32 first 1089#u32 (by rw [v2]; scalar_tac)
  rw [v2] at v5
  change i7.val = (a.val*33+b.val)*1089 at v5
  obtain ⟨i8,m6,n6,v6⟩ := Straight.plus32 i7 second (by rw [v5,v4]; scalar_tac)
  unfold gnu_hash_loop0.body
  simp only [nextItem s i q qs eq,bind_ok,uncurry,a0,b1,c2,d3,lift,m1,n1,m2,n2,m3,n3,m4,n4,m5,n5,m6,n6,WP.spec_ok]
  refine ⟨_,rfl,?_⟩
  simp only [core.num.U32.wrapping_add_val_eq,core.num.U32.wrapping_mul_val_eq,UScalar.size_def,v6,v5,v4]
  rfl

end Relr.Dynamic.Index.Extracted
