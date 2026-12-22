import LinkCandidateProjection

/-! The cached model selects the same placement and body as the
typed Rust producer. This comparison happens before the lazy
comparison callback is run. -/
namespace LinkPatch.Builder.Row
open Aeneas Aeneas.Std Result PatchPolicy Admission Cache

variable {r : Row} {c : Columns} {o : Locations}

theorem placement (ok : Bound r c o) (prior : Scan.Block) :
    (r.record c o).placed (size r.data) (size prior) =
      (r.ordinaryAt prior c.previous).map (fun p => p.1.val) := by
  have found : (r.record c o).previous.region = r.job.map (fun p => (p.1.val,p.2.val)) := rfl
  unfold Stored.Record.placed ordinaryAt
  rw [found]
  cases r.job with
  | none => rfl
  | some p =>
    simp [ready_eq o prior p ok.valid,ok.present,ok.full,guard]

theorem faithful (ok : Bound r c o) (prior : Scan.Block) {pair : Std.U64 × Std.U64}
    (hit : r.ordinaryAt prior c.previous = some pair) :
    (r.record c o).body (Scan.memory r.data) pair.1.val = (r.input prior c.previous pair).body := by
  simp only [ordinaryAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨p,_,_,pass,rfl⟩ := hit
  simp [guard] at pass
  have eligibleRow := admitted pass.2.2.2.2
  have inside := (of_decide_eq_true eligibleRow.ready.fits).2.1
  simp only [input] at inside
  simp only [Stored.Record.body,record,Admission.Input.body,Scan.Request.source,
    Scan.Request.job,Scan.Job.copy,input,Scan.part_read r.data inside]
  have valid := ok.valid
  simp only [recognized,List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with h|h|h|h <;>
    simp [Stored.mode,Columns.previous,translate,mode,h,raw]

theorem selection (ok : Bound r c o) (prior : Scan.Block) :
    Stored.select (r.record c o) (Scan.memory r.data) (size r.data) (size prior) =
      (r.prepare prior).map (List.map Input.body) := by
  rw [Stored.select,placement ok,prepare,ok.read]
  simp only [guard,ok.valid,ite_true,Option.bind_eq_bind,Option.bind_some]
  cases h : r.ordinaryAt prior c.previous with
  | none =>
    simp [skipping r o ok.valid]
  | some p =>
    simp [faithful ok prior h]

end LinkPatch.Builder.Row
#print axioms LinkPatch.Builder.Row.placement
#print axioms LinkPatch.Builder.Row.faithful
#print axioms LinkPatch.Builder.Row.selection
