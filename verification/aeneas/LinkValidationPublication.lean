import LinkValidationMixed
import LinkMutationDelivery

/-! Carry the validator's entire operation list to the extracted
mutation and publication paths. Destination and worker sorts may
break ties independently. No prior classification or successful
mutation is required. -/
namespace LinkPatch.Validation.Combined
open Aeneas Aeneas.Std Result Admission Relr Relr.Store Relr.Elf Partition
open Mutation Mutation.Route

variable {old : ByteArray} {before now : List ByteArray} {hashed : Bool}
    {p : Predict.Prediction} {host : old.size ≤ Std.Usize.max}
    {is : List Input} {groups : List (List Input)}

theorem direct (capacity : old.size * 2 + 1 ≤ Std.Usize.max)
    (made : Predict.predict old before now hashed = .ok p)
    (encoded : Encodes (Field.buffer old host) p.edits is)
    (enumerated : groups.flatten.Perm is) (here : Bool) (threads : Nat) :
    let ops := operations old groups
    let cs := Mixed.sections ops
    ∃ fits, (ops = [] → p.out = old) ∧
      (∀ order, Ordered (order cs) cs → run old.size groups order = ok (some ops)) ∧
      ∀ sort, Ordered (sort cs) cs → ∀ (s : Services) final,
        Batch.deliver {s with validated := true} here threads ops sort (Field.buffer old host) final ↔
          final = Batch.outcome {s with validated := true} here threads ops (Field.buffer p.out fits) := by
  obtain ⟨perm,_,_,valid⟩ := planned made encoded enumerated
  obtain ⟨_,fits,same,effect⟩ := Batch.determined capacity made perm here threads
  exact ⟨fits,same,valid,fun _ sorted s => effect _ sorted {s with validated := true}⟩

end LinkPatch.Validation.Combined
#print axioms LinkPatch.Validation.Combined.direct
