import Bitmap
import MarkLayout
import MarkArithmetic

/-! Full words emit their coordinates by extending with a mapped range.
Both bounds of that iterator's size hint equal its exact contribution. -/
open Aeneas Aeneas.Std Result alloc.vec bitmap
open core.iter.traits.iterator core.iter.traits.collect core.iter.adapters
namespace Wasm.Marks

abbrev generator := Reachable.materialize_bits.closure.Insts.CoreOpsFunctionFnMutTupleUsizePairUsizeUsize
abbrev rangeIt := IteratorRange core.iter.range.StepUsize
abbrev mapped := IteratorMap rangeIt generator

def sequence (r a e : Std.Usize) : map.Map (core.ops.range.Range Std.Usize) Std.Usize :=
  ⟨⟨a,e⟩,r⟩

theorem hint (r a e : Std.Usize) :
    ∃ n, mapped.size_hint (sequence r a e) = ok (n,some n) ∧ n.val = e.val - a.val :=
  core.iter.range.IteratorRange.size_hint.usize ⟨a,e⟩

theorem extend (r a e : Std.Usize) (v : Output) (size : Nat) (length : e.val - a.val = size)
    (room : v.val.length + size ≤ Usize.max) :
    ∃ out, Vec.extend (IntoIterator.Blanket mapped) v (sequence r a e) = ok out ∧
      project out = project v ++ row r.val (List.range' a.val size) := by
  obtain ⟨xs,run,vals⟩ := Iterator.Yields.range a e
  rw [length] at vals
  have len := congrArg List.length vals
  simp at len
  have taken : mapped.Yields (sequence r a e) (xs.map (Prod.mk r)) :=
    run.map generator r (Prod.mk r) (by intros; rfl)
  have fit : (v.val ++ xs.map (Prod.mk r)).length ≤ Usize.max := by simpa [len] using room
  have appended := Vec.extend_eq (IntoIterator.Blanket mapped) v (sequence r a e)
    (i := sequence r a e) rfl taken fit
  refine ⟨_,appended,?_⟩
  rw [← vals]
  simp [project,point,row,List.map_map,Function.comp_def]

theorem reserve (v : Output) (n cap : Std.Usize) (space : v.val.length+n.val ≤ cap.val) :
    ∃ total : Std.Usize, v.len + n = ok total ∧ total ≤ cap := by
  obtain ⟨sum,add,val⟩ := returned (Std.Usize.add_spec (x := v.len) (y := n) (by
    simp; scalar_tac))
  exact ⟨sum,add,by simpa [val] using space⟩

#print axioms hint
#print axioms extend
#print axioms reserve
end Wasm.Marks
