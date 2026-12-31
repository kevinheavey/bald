import TargetRecords

/-! Two files with 3 sections and 1. An absolute target with a small addend is packed. An indirect target with an addend outside the signed byte range goes to the pool. -/
open Aeneas Aeneas.Std Result
open bald_icf_refine
open bald_icf_types (Target)
open bald_icf_types.target_record
namespace TargetRecordsExample

/-- The files' sections are numbered from 0, 3 and 4 on, if they are numbered. -/
theorem counted : ∃ o, starts (core.iter.traits.collect.IntoIteratorVec Std.Usize) (.from [3#usize,1#usize] (by simp; scalar_tac)) = ok o ∧
    ∀ v, o = some v → TargetRecords.Numbered v.val ∧ v.val.length = 3 :=
  TargetRecords.starts_exact (core.iter.traits.collect.IntoIteratorVec Std.Usize) (.from [3#usize,1#usize] (by simp; scalar_tac)) _ [3#usize,1#usize] rfl
    (by
      have := core.iter.traits.iterator.Iterator.Yields.ofVec (.from [3#usize,1#usize] (by simp; scalar_tac) : alloc.vec.Vec Std.Usize)
      rwa [alloc.vec.Vec.from_val] at this) (by simp; scalar_tac)

def pooled : Target := .Indirect ⟨1#u32,2#u32⟩ 128#u64
def context : TargetContext := ⟨.from [0#u32,3#u32,4#u32] (by simp; scalar_tac),.from [pooled] (by simp; scalar_tac)⟩

/-- A second target gets index 1, and the later pool still has it. -/
theorem stored : ∃ c, context.store (.Lsda 5#u64) = ok c ∧ c.head.val = 31 := by
  obtain ⟨c,run,is,_⟩ := TargetRecords.pool_exact context (.Lsda 5#u64) (by simp [context]) (by simp [context]; scalar_tac)
  exact ⟨c,run,by simpa [context,TargetRecords.wideTag] using is⟩

/-- A packed target differs from one in the pool, and that one equals itself. -/
theorem compared : targets_equal (.from [0#u32] (by simp; scalar_tac)) ⟨145#u64⟩ ⟨15#u64⟩ context = ok false ∧
    targets_equal (.from [0#u32] (by simp; scalar_tac)) ⟨15#u64⟩ ⟨15#u64⟩ context = ok true := by
  have numbered : TargetRecords.Numbered context.starts.val := ⟨by simp [context]⟩
  have pool : TargetRecords.Holds context ⟨15#u64⟩ pooled := .inr ⟨by simp [TargetRecords.wideTag,pooled],by simp [context]⟩
  have small : TargetRecords.Holds context ⟨145#u64⟩ (.Absolute 9#u64 0#u64) := .inl (by simp [TargetRecords.packed,TargetRecords.word,TargetRecords.signed])
  constructor
  · rw [TargetRecords.equal_exact context numbered _ _ _ _ _ small pool (by simp [pooled])]
    simp [pooled]
  · rw [TargetRecords.equal_exact context numbered _ _ _ _ _ pool pool (by simp [pooled])]
    simp [pooled]

#print axioms counted
#print axioms stored
#print axioms compared
end TargetRecordsExample
