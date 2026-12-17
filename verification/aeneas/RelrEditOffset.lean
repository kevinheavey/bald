import RelrEdit
import RelrCheckpoint

/-! Prefer existing load segments, then the patch's code, rodata and data
areas, in that order. A site can lie in reserved but as yet unused space. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Edit
open decode Reader

def areas (st : State) := [st.code, st.rodata, st.data]

def AreaRoom (st : State) : Prop :=
  ∀ a ∈ areas st, a.offset.val + a.capacity.val < 2^64

def added (x : Std.U64) (a : Area) : Option Std.U64 :=
  if a.vaddr.val ≤ x.val ∧ x.val - a.vaddr.val < a.capacity.val
  then some (scalar (a.offset.val + (x.val - a.vaddr.val)))
  else none

def locate (image : Image) (st : State) (x : Std.U64) : Option Std.U64 :=
  (fileOffset image.parsed.elf x).map scalar <|> (areas st).findSome? (added x)

private abbrev callback := offset.closure.Insts.CoreOpsFunctionFnMutTupleShared4AreaOptionU64

private theorem checkArea (x : Std.U64) (a : Area) (room : a.offset.val + a.capacity.val < 2^64) :
    offset.closure.Insts.CoreOpsFunctionFnMutTupleShared4AreaOptionU64.call_mut x a = ok (added x a, x) := by
  simp only [offset.closure.Insts.CoreOpsFunctionFnMutTupleShared4AreaOptionU64.call_mut,
    offset.closure.Insts.CoreOpsFunctionFnTupleShared4AreaOptionU64.call,
    Area.impl.vaddr, lift, bind_ok]
  have sub := Std.U64.checked_sub_bv_spec x a.vaddr
  cases h : Std.U64.checked_sub x a.vaddr <;> rw [h] at sub
  · simp [added, Nat.not_le.mpr sub, core.option.Option.filter, core.option.Option.map]
  rename_i delta
  obtain ⟨lo, eq, _⟩ := sub
  simp [core.option.Option.filter, core.option.Option.map, added, lo, eq, Area.impl.capacity,
    offset.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared6U64Bool.call_once]
  by_cases fits : x.val - a.vaddr.val < a.capacity.val
  · obtain ⟨run, val⟩ := add64 a.offset delta (by omega)
    have same : Std.U64.wrapping_add a.offset delta = scalar (a.offset.val + (x.val - a.vaddr.val)) := by
      rw [← eq, ← val, asScalar]
    simp [*, offset.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once,
      Area.impl.offset]
  · simp [fits]

private theorem searchAreas (x : Std.U64) (s : Slice Area) (i : Nat) (xs : List Area)
    (eq : s.val.drop i = xs) (room : ∀ a ∈ xs, a.offset.val + a.capacity.val < 2^64) :
    ∃ rest, core.slice.iter.IteratorSliceIter.find_map callback ⟨s, i⟩ x =
      ok (xs.findSome? (added x), rest) := by
  unfold core.slice.iter.IteratorSliceIter.find_map core.iter.traits.iterator.Iterator.find_map.default
  induction xs generalizing i with
  | nil =>
    have stop : s.val.length ≤ i := by simpa using eq
    refine ⟨⟨s, i⟩, ?_⟩
    rw [loop.eq_1]
    simp [core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr stop]
  | cons a xs ih =>
    obtain ⟨safe, more⟩ := List.forall_mem_cons.mp room
    have next := nextItem s i a xs eq
    have test := checkArea x a safe
    rw [loop.eq_1]
    cases h : added x a with
    | some dest => exact ⟨⟨s, i+1⟩, by simp [next, test, h]⟩
    | none =>
      obtain ⟨rest, run⟩ := ih (i+1) (by rw [← List.drop_drop, eq]; rfl) more
      exact ⟨rest, by simpa [next, test, h] using run⟩

theorem mapped (image : Image) (st : State) (x : Std.U64)
    (fits : FileOffsets image.parsed.elf) (room : AreaRoom st) :
    offset image st x = ok (locate image st x) := by
  obtain ⟨r, run, eq⟩ := returned (offsetOf image.parsed.elf x fits)
  simp only [offset, Image.Insts.CoreOpsDerefDerefParsedImage.deref, bind_ok, run, locate, ← eq]
  cases r with
  | some dest => simp [core.option.Option.or_else, asScalar]
  | none =>
    let a := Array.make 3#usize [st.code, st.rodata, st.data]
    obtain ⟨rest, searched⟩ := searchAreas x a.to_slice 0 (areas st) (by simp [a, areas]) room
    simp [core.option.Option.or_else,
      offset.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once,
      lift, core.slice.Slice.iter, searched, callback, a] at *

end Relr.Extracted.Edit
