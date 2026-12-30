import RunForward
import WasmSegmentWrite
import WasmSegmentMove

/-! The data of a module at fixed addresses, and of a movable one with thread-locals. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_segments RunForward
open core.iter.traits.iterator (IteratorSliceIter)
namespace WasmSegmentExample
open WasmData WasmSegment
open CoreLink (Codec putAll)

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

instance types : Foreign Unit where
  type0 := Unit
instance calls : Calls Unit where
  function0 _ f := ok (.Ok (), f)
  function1 _ f := ok (.Ok (), f)
  function2 _ v _ := ok (.Ok (), v)
  function3 _ v := ok (.Ok (), v)
  function4 _ v _ := ok (.Ok 0#usize, v)
  function5 _ _ _ _ := ok ()

/-- Three bytes at 1024, and one that `memory.init` puts somewhere. -/
def pieces : Slice (Option Std.U64 × Slice Std.U8) := slice [(some 1024#u64, slice [1#u8, 2#u8, 3#u8]), (none, slice [4#u8])]

/-- The section has both segments, with the instructions for the address of the first. -/
theorem emitted : ∃ out : alloc.vec.Vec Std.U8,
    segments.emit_data (IteratorSliceIter _) ⟨fun v => ok v, fun _ v => ok v⟩ (⟨slice []⟩ : alloc.vec.Vec Std.U8) ⟨pieces, 0⟩ false = ok (.Ok (), out) ∧
      LinkBytes.bytes out.val = CoreLink.single 11 ++ Codec.blob.put (Codec.u32.put 2 ++
        putAll (piece false) [(some 1024#u64, slice [1#u8, 2#u8, 3#u8]), (none, slice [4#u8])]) := by
  have run : ∃ out : alloc.vec.Vec Std.U8, segments.emit_data (IteratorSliceIter _) ⟨fun v => ok v, fun _ v => ok v⟩ (⟨slice []⟩ : alloc.vec.Vec Std.U8)
      ⟨pieces, 0⟩ false = ok (.Ok (), out) := by
    set_option maxRecDepth 100000 in
    forward [pieces, slice]
  obtain ⟨out, run⟩ := run
  have all : (IteratorSliceIter _).Yields ⟨pieces, 0⟩ pieces.val := by simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice pieces 0
  rw [show pieces.val = _ from Slice.from_val _ _] at all
  obtain ⟨-, -, is⟩ := emit_ok all rfl run
  refine ⟨out, run, ?_⟩
  rw [ite_eq_right (by simp)] at is
  rw [is, show (⟨slice []⟩ : alloc.vec.Vec Std.U8).val = [] from Slice.from_val _ _]
  exact ByteArray.empty_append

/-- Two bytes at 0, none at 8 and a thread-local one at 12. -/
def parts : Slice segments.Output :=
  slice [⟨"", ⟨some 1#u32, 0#u64, 2#u32, false⟩, .Borrowed (slice [1#u8, 2#u8])⟩, ⟨"", ⟨none, 8#u64, 0#u32, false⟩, .Borrowed (slice [])⟩,
    ⟨"", ⟨some 0#u32, 12#u64, 1#u32, true⟩, .Borrowed (slice [7#u8])⟩]

theorem parts_val : parts.val = [⟨"", ⟨some 1#u32, 0#u64, 2#u32, false⟩, .Borrowed (slice [1#u8, 2#u8])⟩, ⟨"", ⟨none, 8#u64, 0#u32, false⟩, .Borrowed (slice [])⟩,
    ⟨"", ⟨some 0#u32, 12#u64, 1#u32, true⟩, .Borrowed (slice [7#u8])⟩] := Slice.from_val _ _

theorem short {n : Nat} (h : n < 128) : (CoreLink.putUnsigned n).size = 1 := by
  rw [CoreLink.putUnsigned, ite_eq_left h]; rfl

/-- All data but the thread-locals is one segment, which has each byte at its address. The template of the thread-locals comes last. -/
theorem moved : ∃ (out all : alloc.vec.Vec Std.U8), all.val = [1#u8, 2#u8] ∧ segments.combined parts true = ok (.Ok (some all)) ∧
    segments.emit_movable (IteratorSliceIter _) (⟨slice []⟩ : alloc.vec.Vec Std.U8) 2#u32 ⟨slice [], 0⟩ parts true 0#u32 = ok (.Ok (), out) ∧
      (∀ a, (lt : a < all.val.length) → all.val[a] = reads ((parts.val.filter (shared true)).map laid) a) ∧
      LinkBytes.bytes out.val = CoreLink.single 11 ++ Codec.blob.put (WasmData.moved 2 0 [] (some all.val) (templates parts.val)) := by
  have both : segments.combined parts true = ok (.Ok (some ⟨slice [1#u8, 2#u8]⟩)) := by
    set_option maxRecDepth 100000 in
    forward [parts, slice]
  have run : ∃ out : alloc.vec.Vec Std.U8, segments.emit_movable (IteratorSliceIter _) (⟨slice []⟩ : alloc.vec.Vec Std.U8) 2#u32 ⟨slice [], 0⟩ parts true 0#u32 =
      ok (.Ok (), out) := by
    set_option maxRecDepth 100000 in
    forward [parts, slice]
  obtain ⟨out, run⟩ := run
  have none_ : (IteratorSliceIter _).Yields (⟨slice [], 0⟩ : core.slice.iter.Iter (Slice Std.U8)) [] := by
    have := core.iter.traits.iterator.Iterator.Yields.ofSlice (slice ([] : List (Slice Std.U8))) 0
    rwa [show (slice ([] : List (Slice Std.U8))).val = [] from Slice.from_val _ _] at this
  have size (l : List Std.U8) {h} : (Slice.from l h).val.length = l.length := by rw [Slice.from_val]
  obtain ⟨-, held⟩ := combined_ok both (by
    rw [parts_val]
    simp [laid, WasmSegment.Chunk.stop, WasmData.text, slice]) (by
    rw [parts_val]
    simp [laid, WasmSegment.Chunk.stop, WasmData.text, slice])
  obtain ⟨r, both', written⟩ := emit_movable_ok none_ run (by
    rw [show (⟨slice []⟩ : alloc.vec.Vec Std.U8).val = [] from Slice.from_val _ _]; show 6 ≤ _; scalar_tac)
  rw [both] at both'
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective both')
  refine ⟨out, _, Slice.from_val _ _, both, run, (held _ rfl).2, ?_⟩
  have := (written ?_).2
  · rw [this, show (⟨slice []⟩ : alloc.vec.Vec Std.U8).val = [] from Slice.from_val _ _]
    exact ByteArray.empty_append
  · have bytes_ : alloc.vec.Vec.val (⟨slice [1#u8, 2#u8]⟩ : alloc.vec.Vec Std.U8) = [1#u8, 2#u8] := Slice.from_val _ _
    have last_ : text (.Borrowed (slice [7#u8])) = [7#u8] := Slice.from_val _ _
    simp [WasmData.moved, short, parts_val, templates, template, last_, whole, putAll, Codec.blob, bytes_]
    have two : (Codec.u32.put 2).size = 1 := short (by decide)
    have zero : (Codec.u32.put 0).size = 1 := short (by decide)
    rw [two, zero]
    scalar_tac

#print axioms emitted
#print axioms moved

end WasmSegmentExample
