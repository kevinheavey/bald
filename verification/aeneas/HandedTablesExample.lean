import HandedTables
import AssembledTablesExample

/-! The two files of `AssembledTablesExample`: the record of the second is in a group with its number, and both files have pins. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_pre bald_par
open AssembledTablesExample
namespace HandedTablesExample

theorem casts : ArmedRecords.Casts (σ := Unit) := fun ws ids run => by
  have run : ok ws = ok ids := run
  rw [← ok_injective run]

def targets : Slice (Slice bald_gc_closure.GcTarget) := .from [.from [] (by simp),.from [] (by simp)] (by simp; scalar_tac)

/-- **The record of the function in file 1 is in a group of file 1**, and section 0 of each file is pinned. -/
theorem grouped : ∃ pre g words records, precompute (σ := Unit) .alone () () files = ok (.Ok pre) ∧ g ∈ pre.fde_groups.val ∧ UScalar.val (ty := .U32) g.file = 1 ∧
    DrainedGroups.Held pre targets files 1 (object 81#u8) words (.from [] (by simp)) records ∧
    (1#u32,[3#u32]) ∈ ArmedRecords.parse (RecordGroups.cut records.val g) ∧
    ∃ t ∈ pre.pinned.val, UScalar.val (ty := .U32) t.file < 2 := by
  obtain ⟨pre,run,pins,_,streams,_⟩ := ran
  have files_ : files.val = [object 17#u8,object 81#u8] := by simp [files]
  obtain ⟨own,_,each_⟩ := HandedTables.handed casts (by rw [files_]; decide) (of_both sound) (AssembledTables.precomputed (by rw [files_]; decide) (of_both fine) run)
  obtain ⟨w,g,words,records,_,_,_,_,held,_,parts⟩ := each_ 1 (object 81#u8) (by rw [files_]; rfl)
  have held := held targets (.from [] (by simp)) (by simp [targets])
  have records_ : records.val = [1#u32,1#u32,3#u32] := by
    have := congrArg (·[1]?) streams
    simpa [held.stream] using this
  obtain ⟨g,mem,same,here⟩ := (parts (1#u32,[3#u32])).mp (by rw [records_]; simp [ArmedRecords.parse])
  obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos (by omega : 0 < pre.pinned.val.length)
  exact ⟨pre,g,words,records,run,mem,same,held,here,t,ht,by have := own t ht; rwa [files_] at this⟩

#print axioms grouped
end HandedTablesExample
