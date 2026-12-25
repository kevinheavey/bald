import LinkCandidateCombined
import LinkValidationEnumeration
import LinkMutationVerified

/-! A successful replay of the measured queue can be produced by
validating an enumeration of the actual candidate inputs. The recorded
completion describes the unique effect of that queue for each allowed
worker sort. The queue is compared with a forecast issued from the
predecessor before the native replay.

The validator here is the model of LinkValidationPlan and
LinkValidationMixed. It is not tied to the compiled code any more: what
the shipped `validate_patch_plan` accepts is proved in PlanFiles. -/
namespace LinkPatch.Builder
open Aeneas Aeneas.Std Result Admission Relr Relr.Store Relr.Elf Partition
open Mutation Mutation.Route LinkObjects LinkPlan LinkReference

theorem confirmed {cache data old prior new template : ByteArray} {before now : List ByteArray}
    {names : List String} {hashed : Bool} {api : Api} {lookup : Blobs}
    {p : Predict.Prediction} {ref compact}
    {t : Receipt.Trial} {id : String} {threads : Nat} {r : Receipt.Record}
    {forecast measured : Grouped.Capture}
    (capacity : old.size * 2 + 1 ≤ Std.Usize.max)
    (source : Source cache data old.size before now names hashed api lookup)
    (made : Predict.predict old before now hashed = .ok p)
    (pass : Stored.expected cache data old.size before now names hashed p.edits = .ok template)
    (cold : Runtime.link (Predict.request now) = .ok ref)
    (checked : auditImage p.job ref = .ok compact)
    (unwind : Unwind.audit now p.job compact ref true = .ok ())
    (work : Mixed.forecast old p ≠ [])
    (sent : Grouped.verify old.size (Mixed.forecast old p) forecast = .ok ())
    (replayed : Grouped.replay t id threads old new prior forecast measured r = .ok ()) :
    new = p.out ∧ Predict.Represents before old ∧ Predict.Represents now new ∧
    Runtime.check (Predict.request now) ref ∧
    Agree p.job.source (observed p.job.source p.native new) (observed p.job.source compact ref) ∧
    ∃ host is actual xs,
      Encodes (Field.buffer old host) p.edits is ∧
      run api lookup before now (Field.buffer old host) (Validation.Combined.operation old.size) =
        issued (Validation.Combined.operation old.size) is ∧
      actual.Perm is ∧ xs.Perm (Mixed.forecast old p) ∧
      Grouped.read old.size measured = .ok (xs.map Grouped.pack) ∧
      Receipt.Agrees t id old new prior (Grouped.expected threads xs) r ∧
      (∀ order, Ordered (order (Mixed.sections xs)) (Mixed.sections xs) →
        Validation.Combined.run old.size [actual] order = ok (some xs)) ∧
      ∀ digests sort, Ordered (sort (Mixed.sections xs)) (Mixed.sections xs) →
        ∃ e, Observed t r old (Batch.used true threads xs) digests e ∧
          ∀ f, Batch.deliver (trial t digests) true threads xs sort (Field.buffer old host) f ↔ f = e := by
  obtain ⟨rfl,xs,perm,read,h⟩ := Grouped.replayed made sent replayed
  obtain ⟨prev,current,_,_,valid,_,_,agree⟩ := Predict.fresh made cold checked unwind
  have host : old.size ≤ Std.Usize.max := by omega
  obtain ⟨is,encoded,called⟩ := certified (fromCache host source pass)
  obtain ⟨actual,same,eq⟩ := Validation.Combined.enumerated encoded perm
  have enumerated : [actual].flatten.Perm is := by simpa using same
  have built := Validation.Combined.direct capacity made encoded enumerated true threads
  dsimp only at built
  rw [eq] at built
  obtain ⟨fits,_,accepted,effect⟩ := built
  refine ⟨rfl,prev,current,valid,agree,host,is,actual,xs,encoded,called _,same,perm,read,h,accepted,?_⟩
  intro digests sort sorted
  refine ⟨_,corresponds h fits (Batch.used true threads xs) digests,?_⟩
  intro f
  have active : xs.isEmpty = false := by
    cases xs with
    | nil => exact False.elim (work (List.Perm.eq_nil perm.symm))
    | cons => rfl
  have result := effect sort sorted (trial t digests) f
  rw [Batch.outcome,active] at result
  exact result

end LinkPatch.Builder
#print axioms LinkPatch.Builder.confirmed
