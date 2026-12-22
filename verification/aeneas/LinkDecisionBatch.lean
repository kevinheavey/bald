import LinkDecisionAssembly
import LinkDecisionSource
import LinkPatchPreflight

/-! All section decisions see the same input image. Recover a complete
ordered patch and an agreement proof with the reference link, without
an observed decision, write program, or output image. -/
namespace LinkPatch.Admission
open Aeneas Aeneas.Std Result Relr Relr.Elf Relr.Store
open LinkObjects LinkReference

def batch : List Input → Result (Option (List Write))
  | [] => ok (some [])
  | i :: is => do
    let head ← compile i
    match head with
    | none => ok none
    | some ws =>
      let tail ← batch is
      ok (tail.map (ws ++ ·))

def Inputs (prior : Scan.Block) (is : List Input) :=
  ∀ i ∈ is, Admitted i ∧ i.p.prior = prior

theorem compileAll {prior : Scan.Block} {is} (args : Inputs prior is) :
    batch is = ok (some (Selection.requests (Scan.memory prior) (is.map Input.body))) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨first,same⟩ := args i List.mem_cons_self
    have tail := ih fun x m => args x (List.mem_cons_of_mem i m)
    simp only [batch,stores first,bind_ok,tail,same]
    rfl

variable {old : ByteArray} {host : old.size ≤ Std.Usize.max} {is : List Input}
  {j : Job} {l : LinkPlan.Layout}

theorem produce (args : Inputs (Field.buffer old host) is)
    (pass : Selection.preflight old (is.map Input.body) j l) :
    ∃ ws out fits, batch is = ok (some ws) ∧
      ws = Selection.requests (bytes old) (is.map Input.body) ∧
      ws.Pairwise LinkDelta.Apart ∧ LinkDelta.Fits old.size ws ∧
      Field.Steps (Field.buffer old host) ws (Field.buffer out fits) ∧
      Selection.Repair old (is.map Input.body) j l out := by
  have program := compileAll args
  rw [Scan.before] at program
  have ok : Selection.ready old (is.map Input.body) := by
    simp only [Selection.preflight,Bool.and_eq_true] at pass
    exact pass.1.1.1.1
  obtain ⟨apart,room,_⟩ := Selection.safe ok
  obtain ⟨b,verified⟩ := Selection.repair pass
  obtain ⟨fits,steps⟩ := Field.execute verified.wrote (fun w m => (room w m).1) host
  exact ⟨_,b,fits,program,rfl,apart,room,steps,verified⟩

theorem fresh {r ref} (args : Inputs (Field.buffer old host) is)
    (parsed : prepare r = .ok j) (linked : link r = .ok ref)
    (pass : Selection.preflight old (is.map Input.body) j l) :
    ∃ ws out fits, batch is = ok (some ws) ∧
      Field.Steps (Field.buffer old host) ws (Field.buffer out fits) ∧
      (∀ stride (order : List Write), order.Perm (splitAll stride ws) →
        ByteStore.batch old order = some out) ∧
      Agree j.source (observed j.source l out) (observed j.source (layout j) ref) := by
  obtain ⟨ws,out,fits,called,rfl,_,_,steps,valid⟩ := produce args pass
  obtain ⟨k,h,cert⟩ := link_correct linked
  rw [parsed] at h
  cases h
  exact ⟨_,out,fits,called,steps,valid.schedule,agree valid.valid cert.2⟩

end LinkPatch.Admission
#print axioms LinkPatch.Admission.compileAll
#print axioms LinkPatch.Admission.produce
#print axioms LinkPatch.Admission.fresh
