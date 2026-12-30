import SegmentNumbers
import SegmentNumberCases

/-! The sections of `SegmentNumberCases`: two of four leave the order, and the segments and notes get the positions of the others. -/
open Aeneas Aeneas.Std Result
open bald_layout_segment_numbers SegmentNumbers SegmentNumberCases
namespace SegmentNumberExample

def outsecs : Slice bald_layout_merge_types.OutputSection := .from [sized 8#u64,sized 0#u64,sized 0#u64,sized 4#u64] (by scalar_tac)
def order : alloc.vec.Vec Id := .from [3#u32,1#u32,2#u32,0#u32] (by scalar_tac)

/-- **Only an empty section leaves the order.** The test keeps the other empty one. -/
theorem dropped : ∃ (out : alloc.vec.Vec Id) (keep : Id → Bool), drop_empty second outsecs order () = ok out ∧ out.val = [3#u32,1#u32,2#u32,0#u32].filter keep ∧
    keep 3#u32 = true ∧ keep 0#u32 = true := by
  have order_ : order.val = [3#u32,1#u32,2#u32,0#u32] := by simp [order]
  have outsecs_ : outsecs.val = [sized 8#u64,sized 0#u64,sized 0#u64,sized 4#u64] := Slice.from_val _ _
  have val (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := U32.cast_Usize_val_eq x
  obtain ⟨out,keep,run,is,gone⟩ := emptied second () (fun id => ⟨_,rfl⟩) outsecs order (by
    rw [order_,outsecs_]
    simp only [List.forall_mem_cons,val]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,by simp⟩)
  rw [order_] at is gone
  rw [outsecs_] at gone
  refine ⟨out,keep,run,is,?_,?_⟩
  · by_contra no
    obtain ⟨s,at_,empty⟩ := gone 3#u32 (by simp) (by simpa using no)
    rw [val] at at_
    obtain rfl : sized 4#u64 = s := by simpa using at_
    exact absurd empty (by decide)
  · by_contra no
    obtain ⟨s,at_,empty⟩ := gone 0#u32 (by simp) (by simpa using no)
    rw [val] at at_
    obtain rfl : sized 8#u64 = s := by simpa using at_
    exact absurd empty (by decide)

def keep (id : Id) : Bool := id = 7#u32 || id = 9#u32
def segments : Slice Segment := .from [segment 0#usize 1#usize,segment 1#usize 1#usize,segment 2#usize 3#usize] (by scalar_tac)
def groups : Slice Group := .from [(0#usize,0#usize,4#u64),(0#usize,2#usize,8#u64)] (by scalar_tac)

theorem before_ : before.val = [7#u32,5#u32,9#u32,2#u32] := Slice.from_val _ _
theorem after_ : after.val = [7#u32,9#u32] := Slice.from_val _ _

/-- **The first segment keeps its first section, and the third one the one at 9.** -/
theorem segments_ : ∃ out, renumber_segments segments before after = ok out ∧
    out.val.map (held after.val) = [[7#u32],[],[9#u32]] := by
  obtain ⟨out,run,kept⟩ := segments_kept keep segments before after (by rw [before_]; decide +kernel) (by rw [before_,after_]; rfl) (by rw [before_]; simp; scalar_tac)
  refine ⟨out,run,?_⟩
  rw [show segments.val = _ from Slice.from_val _ _] at kept
  generalize out.val = l at kept ⊢
  obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | _⟩⟩⟩ := kept
  have a := a.holds (by decide) (by rw [before_]; decide)
  have b := b.holds (by decide) (by rw [before_]; decide)
  have c := c.holds (by decide) (by rw [before_]; decide)
  simp only [List.map_cons,List.map_nil,a,b,c,before_]
  rfl

/-- **The groups of notes keep their first and last section.** -/
theorem notes_ : ∃ ends out, note_ends groups before = ok ends ∧ renumber_notes ends.slice after = ok out ∧ List.Forall₂ (Moved before.val after.val) groups.val out.val := by
  refine notes_kept groups before after ?_
  rw [show groups.val = _ from Slice.from_val _ _,before_,after_]
  simp only [List.forall_mem_cons]
  exact ⟨⟨⟨7#u32,by simp,rfl⟩,7#u32,by simp,rfl⟩,⟨⟨7#u32,by simp,rfl⟩,9#u32,by simp,rfl⟩,by simp⟩

#print axioms dropped
#print axioms segments_
#print axioms notes_
end SegmentNumberExample
