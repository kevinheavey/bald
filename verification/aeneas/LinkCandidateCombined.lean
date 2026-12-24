import LinkCandidatePublication
import LinkValidationPublication

/-! Lift the cache alignment result to all three decisions. The
constructor supplies the old and current inputs. The validator uses
the resulting OutputPatch and its input file. The comparison with a
fresh Lean link concerns the resulting mapped file, independently of
the outcome of subsequent publication.

The validator here is the model of LinkValidationPlan and
LinkValidationMixed. It is not tied to the compiled code any more: what
the shipped `validate_patch_plan` accepts is proved in PlanFiles. -/
namespace LinkPatch.Builder
open Aeneas Aeneas.Std Result Admission Relr Relr.Store Relr.Elf Partition
open Mutation Mutation.Route LinkObjects LinkPlan LinkReference

theorem combined {is : List Input} (limit : Nat) :
    issued (Validation.Combined.operation limit) is = Validation.Combined.list limit is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [issued,Validation.Combined.list,ih]
    simp only [sectionOutput,Validation.Combined.inspect]
    congr 1
    funext a
    cases a with
    | none => rfl
    | some v => cases v <;> rfl

noncomputable def validateAll (graph : Option Unit) (api : Api) (cache : Blobs)
    (before now : List ByteArray) (prior : Scan.Block) (size : Nat)
    (order : List Copy → List Copy) : Result (Option (List Mixed.Operation)) :=
  match graph with
  | none => fail .panic
  | some () => do
    let candidates ← run api cache before now prior (Validation.Combined.operation size)
    ok (candidates.bind fun ops =>
      (Validation.finishPlan order (Mixed.sections ops)).map (fun _ => ops))

noncomputable def plan := validateAll Validation.Combined.projection

theorem publishAll {cache data old template : ByteArray} {before now : List ByteArray}
    {names : List String} {hashed : Bool} {api : Api} {lookup : Blobs}
    {p : Predict.Prediction} {ref compact}
    (capacity : old.size * 2 + 1 ≤ Std.Usize.max)
    (source : Source cache data old.size before now names hashed api lookup)
    (made : Predict.predict old before now hashed = .ok p)
    (pass : Stored.expected cache data old.size before now names hashed p.edits = .ok template)
    (cold : Runtime.link (Predict.request now) = .ok ref)
    (checked : auditImage p.job ref = .ok compact)
    (unwind : Unwind.audit now p.job compact ref true = .ok ())
    (here : Bool) (threads : Nat) :
    let ops := Mixed.forecast old p
    let cs := Mixed.sections ops
    Runtime.check (Predict.request now) ref ∧
    Agree p.job.source (observed p.job.source p.native p.out) (observed p.job.source compact ref) ∧
    (ops = [] → p.out = old) ∧
    ∃ host fits,
      (∀ order, Ordered (order cs) cs →
        plan api lookup before now (Field.buffer old host) old.size order = ok (some ops)) ∧
      ∀ sort, Ordered (sort cs) cs → ∀ (s : Services) final,
        Batch.deliver {s with validated := true} here threads ops sort (Field.buffer old host) final ↔
          final = Batch.outcome {s with validated := true} here threads ops (Field.buffer p.out fits) := by
  have host : old.size ≤ Std.Usize.max := by omega
  obtain ⟨is,encoded,evaluated⟩ := certified (fromCache host source pass)
  obtain ⟨_,_,_,_,valid,_,_,agrees⟩ := Predict.fresh made cold checked unwind
  have perm : [is].flatten.Perm is := by simp
  have built := Validation.Combined.direct capacity made encoded perm here threads
  have eq : Validation.Combined.operations old [is] = Mixed.forecast old p := by
    simp [Validation.Combined.operations,Mixed.forecast,encoded.2]
  dsimp only at built
  rw [eq] at built
  obtain ⟨fits,same,accepted,effect⟩ := built
  refine ⟨valid,agrees,same,host,fits,?_,effect⟩
  intro order sorted
  have delivered := accepted order sorted
  unfold Validation.Combined.run at delivered
  unfold plan
  rw [Validation.Combined.decoded] at delivered ⊢
  simp only [validateAll,evaluated,combined]
  simpa only [Validation.Combined.validate,List.flatten_cons,List.flatten_nil,List.append_nil] using delivered

end LinkPatch.Builder
#print axioms LinkPatch.Builder.combined
#print axioms LinkPatch.Builder.publishAll
