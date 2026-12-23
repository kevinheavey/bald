import LinkReferenceDynamicTlsBatch
import LinkReferenceDynamicTlsScope
import LinkReferenceDynamicCopy
import LinkReferenceDynamicGotProofs
import LinkReferenceDynamicIbt
import LinkReferenceDynamicGcRuntime
import LinkReferencePropertyProofs

/-! The property words come from the selected files, even if their
last code and frame are collected. The IBT bit controls both branch
targets in the actual TLS resolver PLT. -/
namespace LinkReference.Dynamic.Properties
open LinkProperty
open Relr.Elf Relr.Dynamic.PltX86

private theorem lookupFilter (rows : Rows) (k : Nat) (test : Nat → Bool) :
    (rows.filter (test ·.1)).lookup k = if test k then rows.lookup k else none := by
  induction rows with
  | nil => simp
  | cons p rows ih =>
    obtain ⟨n,v⟩ := p
    by_cases eq : k = n
    · subst n
      cases h : test k <;> simp [h,ih]
    have ne := beq_eq_false_iff_ne.mpr eq
    cases h : test n <;> simp [List.lookup_cons,ne,h,ih]

/-- The entry object's optional baseline ISA request cannot change
any other property, including a marker or an explicit zero size. -/
theorem baselineOther (rows : Rows) {k : Nat} (other : k ≠ isaNeeded) :
    (Ibt.baseline rows).lookup k = rows.lookup k := by
  have ne := beq_eq_false_iff_ne.mpr other
  unfold Ibt.baseline
  dsimp only
  rw [List.lookup_append,List.lookup_append,List.lookup_cons,ne,
    lookupFilter rows k (fun n => decide (n < isaNeeded)),
    lookupFilter rows k (fun n => decide (n > isaNeeded))]
  rcases Nat.lt_or_gt_of_ne other with lt | gt
  · simp [lt,Nat.not_lt_of_ge (Nat.le_of_lt lt)]
  · simp [gt,Nat.not_lt_of_ge (Nat.le_of_lt gt)]

theorem collected {p q : Libc.Program} {g : Relr.Dynamic.Gc.Graph}
    (done : GcRuntime.collect p g = .ok q) (startup : Bool) :
    merge (q.files.map Batch.ObjectFile.owner) startup =
      merge (p.files.map Batch.ObjectFile.owner) startup := by
  unfold GcRuntime.collect at done
  obtain ⟨_,_,done⟩ := LinkObjects.bind_read done
  obtain ⟨_,_,done⟩ := LinkObjects.bind_read done
  cases done
  simp only [List.map_map,Function.comp_def,GcRuntime.keep,Batch.Common.sweep]

end LinkReference.Dynamic.Properties
