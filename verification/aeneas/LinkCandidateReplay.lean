import LinkCandidateFiles
import LinkValidationPlan
import LinkPatchBodies

/-! This model of the builder receives raw cache blobs and object files. Nothing compares it with
the compiled code: what the shipped `build_patch_file` plans is proved in PlanBuild.
Compare its preconditions and placed inputs with the independent
forecast. Do not assume any edit tags, produced operations or writes. -/
namespace LinkPatch.Builder
open Aeneas Aeneas.Std Result Admission Relr Relr.Store Relr.Elf

noncomputable def run {α} (api : Api) (cache : Blobs)
    (before now : List ByteArray) (prior : Scan.Block) (sink : Emit α) :
    Result (Option (List α)) :=
  match files api cache before now with
  | none => ok none
  | some rs => evaluate prior sink rs

def audit (api : Api) (cache : Blobs) (before now : List ByteArray) (prior : Scan.Block)
    (edits : List Selection.Body) : Bool :=
  match files api cache before now >>= prepare prior with
  | none => false
  | some is => Selection.same (is.map Input.body) edits

variable {api : Api} {cache : Blobs} {before now : List ByteArray} {prior : Scan.Block}
    {edits : List Selection.Body}

theorem certified (pass : audit api cache before now prior edits) :
    ∃ is, Encodes prior edits is ∧
      ∀ {α} (sink : Emit α), run api cache before now prior sink = issued sink is := by
  unfold audit at pass
  split at pass
  · contradiction
  next is h =>
    obtain ⟨rs,found,ready⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨is,⟨(checked ready (withData Admission.decode)).1,Selection.same_iff.mp pass⟩,?_⟩
    intro α sink
    simp only [run,found,(checked ready sink).2]

variable {old : ByteArray} {hashed : Bool} {p : Predict.Prediction} {host : old.size ≤ Std.Usize.max}

theorem stores (made : Predict.predict old before now hashed = .ok p)
    (pass : audit api cache before now (Field.buffer old host) p.edits) :
    let ws := Selection.requests (bytes old) p.edits
    run api cache before now (Field.buffer old host) (withData Admission.decode) = ok (some ws) ∧
    ∃ fits, Field.Steps (Field.buffer old host) ws (Field.buffer p.out fits) ∧
      ∀ stride (order : List Write), order.Perm (splitAll stride ws) →
        ByteStore.batch old order = some p.out := by
  obtain ⟨is,encoded,evaluated⟩ := certified pass
  rw [evaluated,fields]
  exact Admission.forecast made encoded

end LinkPatch.Builder
#print axioms LinkPatch.Builder.certified
#print axioms LinkPatch.Builder.stores
