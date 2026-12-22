import LinkMutationWrites
import LinkPatchQueue

/-! The mapped result and dirty intervals for any native enumeration
of the forecast. No assumption about an observed publication, choice
of worker branch or the bytes at the end of the mapping is required. -/
namespace LinkPatch.Mutation
open Aeneas Aeneas.Std Result Relr Relr.Store Relr.Elf Partition

variable {old : ByteArray} {before now : List ByteArray} {p : Predict.Prediction}
    {hashed : Bool} {data : ByteArray}

theorem mapped (host : old.size * 2 + 1 ≤ Std.Usize.max)
    (made : Predict.predict old before now hashed = .ok p)
    (pure : Launch.onlyWindows (bytes old) p.edits)
    (valid : Queue.verify old.size (Launch.windows (bytes old) p.edits) data = .ok ())
    (here : Bool) (threads : Nat) :
    let ops := Launch.windows (bytes old) p.edits
    let used := eligible here threads true ops
    ∃ xs small fits, readPlan data old.size = .ok xs ∧ xs.Perm ops ∧
      LinkObjects.Observed.Produced (some old) .patch (.patch old data) p.out ∧
      (∃ is, Admission.Encodes (Field.buffer old small) p.edits is ∧
        Admission.batch is = ok (some (ops.flatMap Copy.writes))) ∧
      ∀ sort, Ordered (sort xs) xs →
        Writes here threads xs sort (Field.buffer old small) used (Field.buffer p.out fits) (dirty xs) ∧
        ∀ seen output rs, Writes here threads xs sort (Field.buffer old small) seen output rs →
          seen = used ∧ output = Field.buffer p.out fits ∧ rs = dirty xs := by
  have small : old.size ≤ Std.Usize.max := by omega
  obtain ⟨_,xs,result,perm,gate⟩ := Queue.applied made pure valid
  have room : xs.length * 2 + 1 ≤ Std.Usize.max := by
    have n := perm.length_eq.trans_le (Launch.count made)
    omega
  obtain ⟨is,fits,encoded,batch,_⟩ := Launch.execute small made pure here threads
  refine ⟨xs,small,fits,result.read,perm,result.produced,⟨is,encoded,batch⟩,?_⟩
  intro sort order
  obtain ⟨_,effect⟩ := execute small room result.safe order result.wrote here threads
  rw [gate] at effect
  exact ⟨effect,fun _ _ _ other => unique other effect⟩

end LinkPatch.Mutation
#print axioms LinkPatch.Mutation.mapped
