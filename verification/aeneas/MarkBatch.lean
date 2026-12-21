import MarkWord

/-! Iterate over one object's slice. The index starts at zero within
the object, independently of its absolute base in the worker bitmap. -/
open Aeneas Aeneas.Std Result bitmap
namespace Wasm.Marks

def wordsRun (watch : Bool) (cap r len : Std.Usize) (it : WIter) (v : Output) :=
  loop (fun (it,v) => wordStep watch cap r len it v) (it,v)

theorem wordCalls (cap r len : Std.Usize) (it : WIter) (v : Output) :
    Reachable.materialize_bits_loop0_loop0 it v r len = wordsRun false cap r len it v ∧
    Reachable.audit_bits_loop0_loop0 it cap v r len = wordsRun true cap r len it v :=
  ⟨rfl,rfl⟩

theorem batch (watch : Bool) (cap r len k : Std.Usize)
    (it more : WIter) (v : Output) (w : Std.U64)
    (step : nextWord it = ok (some (k,w),more)) (valid : k.val < span len.val)
    (pad : ∀ c ∈ part k.val w, c < len.val)
    (space : v.val.length + (part k.val w).length ≤ cap.val) :
    ∃ out, wordStep watch cap r len it v = ok (.cont (more,out)) ∧
      project out = project v ++ row r.val (part k.val w) := by
  by_cases nz : w = 0#u64
  · subst w
    have empty : hot 0#u64.bv = [] := cold
    exact ⟨v,skip watch cap r len k it more v step,by simp only [row,part,empty,List.map_nil,List.append_nil]⟩
  · exact chosenRange watch cap r len k it more v w step nz valid
      (fun _ h => pad _ (List.mem_map.mpr ⟨_,h,rfl⟩)) (by simpa [part] using space)

theorem suffixWords (watch : Bool) (cap r len k : Std.Usize) (v : Output)
    (s : Slice Std.U64) (xs : List Std.U64)
    (size : s.val.length = span len.val)
    (tail : s.val.drop k.val = xs)
    (pad : ∀ c ∈ columns k.val xs, c < len.val)
    (space : v.val.length + (columns k.val xs).length ≤ cap.val) :
    ∃ out, wordsRun watch cap r len (cursor s k) v = ok out ∧
      project out = project v ++ row r.val (columns k.val xs) := by
  unfold wordsRun
  induction xs generalizing k v with
  | nil =>
    have step := endWords watch cap r len _ v (finish s k tail)
    refine ⟨v,?_,by simp [columns,row]⟩
    rw [loop.eq_def]
    simp [step]
  | cons w xs ih =>
    have valid : k.val < span len.val := by
      have := congrArg List.length tail
      simp at this
      omega
    obtain ⟨j,advance,next,rest⟩ := move s k tail
    rw [columns] at pad space ⊢
    simp only [List.forall_mem_append] at pad
    rw [List.length_append] at space
    obtain ⟨mid,step,get⟩ := batch watch cap r len k _ _ v w advance valid pad.1 (by omega)
    rw [← next] at pad space ⊢
    have more : mid.val.length + (columns j.val xs).length ≤ cap.val := by
      have e := congrArg List.length get
      simp only [projection,List.length_append,row,List.length_map] at e
      omega
    obtain ⟨out,run,items⟩ := ih j mid rest pad.2 more
    refine ⟨out,?_,?_⟩
    · rw [loop.eq_def]
      simp only [step,bind_ok]
      exact run
    · simp [items,get,row]

#print axioms wordCalls
#print axioms batch
#print axioms suffixWords
end Wasm.Marks
