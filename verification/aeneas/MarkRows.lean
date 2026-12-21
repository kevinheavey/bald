import MarkVisit

/-! Accumulate the rows in their enumeration order. A bound on the
whole suffix pays for each prefix, including rows of length zero. -/
open Aeneas Aeneas.Std Result bitmap
namespace Wasm.Marks

def rowsRun (watch : Bool) (cap : Std.Usize) (ws : Words) (it : DIter) (v : Output) :=
  loop (fun (it,v) => visit watch cap ws it v) (it,v)

theorem rowCalls (cap : Std.Usize) (ws : Words) (it : DIter) (v : Output) :
    Reachable.materialize_bits_loop0 it ws v = rowsRun false cap ws it v ∧
    Reachable.audit_bits_loop0 it ws cap v = rowsRun true cap ws it v := ⟨rfl,rfl⟩

theorem suffixRows (watch : Bool) (cap i : Std.Usize) (ws : Words) (v : Output)
    (s : Slice Cell) (ds : List Cell)
    (tail : s.val.drop i.val = ds)
    (valid : ∀ d ∈ ds, stop d ≤ ws.val.length ∧ Padded d ws.val)
    (space : v.val.length + (table i.val ds ws.val).length ≤ cap.val) :
    ∃ out, rowsRun watch cap ws (cursor s i) v = ok out ∧
      project out = project v ++ table i.val ds ws.val := by
  unfold rowsRun
  induction ds generalizing i v with
  | nil =>
    have step := endRows watch cap ws _ v (finish s i tail)
    refine ⟨v,?_,by simp [table]⟩
    rw [loop.eq_def]
    simp [step]
  | cons d ds ih =>
    obtain ⟨j,advance,next,rest⟩ := move s i tail
    simp only [List.forall_mem_cons] at valid
    rw [table,List.length_append,← next] at space
    rw [table,← next]
    obtain ⟨mid,step,get⟩ := visitRow watch cap i ws _ _ v d advance valid.1.1 valid.1.2
      (by simp only [row,List.length_map] at space; omega)
    have more : mid.val.length + (table j.val ds ws.val).length ≤ cap.val := by
      have e := congrArg List.length get
      simp only [projection,List.length_append] at e
      omega
    obtain ⟨out,run,items⟩ := ih j mid rest valid.2 more
    refine ⟨out,?_,?_⟩
    · rw [loop.eq_def]
      simp only [step,bind_ok]
      exact run
    · simp [items,get]

#print axioms rowCalls
#print axioms suffixRows
end Wasm.Marks
