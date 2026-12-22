import LinkCandidateReplay

/-! Feed the builder's window calls to validation, then pass its
nonempty result to the serial or parallel mutation and publication
route. The validator and the worker driver may use different sorts. -/
namespace LinkPatch.Builder
open Aeneas Aeneas.Std Result Admission Relr Relr.Store Relr.Elf Partition
open Mutation Mutation.Route

noncomputable def validatedWith (graph : Option Unit) (api : Api) (cache : Blobs)
    (before now : List ByteArray) (prior : Scan.Block) (size : Nat)
    (order : List Copy → List Copy) : Result (Option (List Copy)) :=
  match graph with
  | none => fail .panic
  | some () => do
    let candidates ← run api cache before now prior (withData (Validation.operation size))
    ok (candidates.bind (Validation.finishPlan order))

noncomputable def validated := validatedWith Validation.projection

variable {api : Api} {cache : Blobs} {before now : List ByteArray} {old : ByteArray}
    {hashed : Bool} {p : Predict.Prediction} {host : old.size ≤ Std.Usize.max}

theorem direct (capacity : old.size * 2 + 1 ≤ Std.Usize.max)
    (made : Predict.predict old before now hashed = .ok p)
    (pure : Launch.onlyWindows (bytes old) p.edits)
    (work : Launch.windows (bytes old) p.edits ≠ [])
    (pass : audit api cache before now (Field.buffer old host) p.edits)
    (here : Bool) (threads : Nat) :
    let xs := Launch.windows (bytes old) p.edits
    let used := eligible here threads true xs
    ∃ fits, ∀ order sort, Ordered (order xs) xs → Ordered (sort xs) xs →
      validated api cache before now (Field.buffer old host) old.size order = ok (some xs) ∧
      ∀ (s : Services) final, Run {s with validated := true} here threads xs sort (Field.buffer old host) final ↔
        final = result {s with validated := true} used (Field.buffer p.out fits) (dirty xs) := by
  obtain ⟨is,encoded,evaluated⟩ := certified pass
  have perm : [is].flatten.Perm is := by simp
  obtain ⟨fits,built⟩ := Validation.direct capacity made pure work encoded perm here threads
  have eq : Validation.operations old [is] = Launch.windows (bytes old) p.edits := by
    simp [Validation.operations,encoded.2]
  rw [eq] at built
  refine ⟨fits,?_⟩
  intro order sort sorted sorted'
  obtain ⟨accepted,effect⟩ := built order sort sorted sorted'
  refine ⟨?_,effect⟩
  unfold Validation.run at accepted
  unfold validated
  rw [Validation.decoded] at accepted ⊢
  simp only [validatedWith,evaluated,windows]
  simpa only [Validation.validate,List.flatten_cons,List.flatten_nil,List.append_nil] using accepted

end LinkPatch.Builder
#print axioms LinkPatch.Builder.direct
