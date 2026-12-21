import MarkBatch

/-! One outer iteration reads the selected slice and restarts its
column counter. Its contribution depends on exactly that object's words. -/
open Aeneas Aeneas.Std Result bitmap alloc.vec
open core.iter.traits.iterator core.iter.adapters
namespace Wasm.Marks

abbrev DIter := enumerate.Enumerate (core.slice.iter.Iter Cell)
abbrev nextRow := enumerate.IteratorEnumerate.next (IteratorSliceIter Cell)

def visit (watch : Bool) (cap : Std.Usize) (ws : Words) (it : DIter) (v : Output) :=
  if watch then Reachable.audit_bits_loop0.body ws cap it v
  else Reachable.materialize_bits_loop0.body ws it v

theorem endRows (watch : Bool) (cap : Std.Usize) (ws : Words) (it : DIter) (v : Output)
    (stop : nextRow it = ok (none,it)) :
    visit watch cap ws it v = ok (.done v) := by
  cases watch <;> simp [visit,Reachable.audit_bits_loop0.body,
    Reachable.materialize_bits_loop0.body,stop]

theorem visitRow (watch : Bool) (cap r : Std.Usize) (ws : Words)
    (it more : DIter) (v : Output) (d : Cell)
    (step : nextRow it = ok (some (r,d),more))
    (valid : stop d ≤ ws.val.length) (pad : Padded d ws.val)
    (space : v.val.length + (columns 0 (block d ws.val)).length ≤ cap.val) :
    ∃ out, visit watch cap ws it v = ok (.cont (more,out)) ∧
      project out = project v ++ row r.val (columns 0 (block d ws.val)) := by
  obtain ⟨m,z,s,ceil,add,access,elements⟩ := segment ws d valid
  have clean : ∀ c ∈ columns 0 (block d ws.val), c < d.2.val := by
    intro c h
    exact ((trueAt _ _ _).mp ((rowMatch pad c).mp h)).1
  obtain ⟨out,run,get⟩ := suffixWords watch cap r d.2 0#usize v s (block d ws.val)
    (by rw [elements,blockLength valid]; rfl) (by simpa using elements) clean space
  refine ⟨out,?_,get⟩
  have calls := wordCalls cap r d.2 (cursor s 0#usize) v
  simp only [cursor,show 0#usize.val = 0 by rfl] at calls run
  cases d
  cases watch <;> simp only [visit,Bool.false_eq_true,↓reduceIte,
    Reachable.audit_bits_loop0.body,Reachable.materialize_bits_loop0.body,step,
    bind_ok,uncurry,ceil,OverflowMode.liftAddSize add,access,core.slice.Slice.iter,
    Iterator.enumerate.trait_default,Iterator.enumerate.default,calls,run]

#print axioms endRows
#print axioms visitRow
end Wasm.Marks
