import Evaluate
import FinishSample
import CollectedInputs

/-! The merge inputs of the two files in FinishSample. -/
open Aeneas Aeneas.Std Result
namespace bald_layout_bin_merge_finish.Two
open FinishSample (vec slice)

private theorem files : pre.per_file.val = [file (slice [508#u32,512#u32]),file (slice [508#u32,1020#u32])] := by simp [pre,vec]

private theorem words {l : List Std.U32} (h) : wordsOf (file (slice l h)).active = l.map (·.val) := by simp [wordsOf,file,slice]

theorem inputs {v} (run : bald_layout_bin_merge_dedup.collect_merge_inputs .alone pre none = ok v) :
    v.val.map (fun x => (x.file.val,x.section.val)) = [(0,1),(1,1),(1,3)] ∧ v.val.Nodup := by
  have small : ∀ p ∈ pre.per_file.val, ∀ w ∈ wordsOf p.active, w / 256 < 2^32 := by
    rw [files]
    intro p mp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mp
    rcases mp with rfl | rfl <;> rw [words] <;> decide
  have apart : ∀ p ∈ pre.per_file.val, ((wordsOf p.active).map (· / 256)).Nodup := by
    rw [files]
    intro p mp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mp
    rcases mp with rfl | rfl <;> rw [words] <;> decide
  refine ⟨?_,(listed .alone pre (by rw [files]; decide) small apart v run).1⟩
  rw [collected .alone pre (by rw [files]; decide) small v run,files]
  simp only [List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,mergedIn,words]
  decide

run_def selected : bald_layout_bin_merge_dedup.collect_merge_inputs .alone pre none

/-- The two files contribute three sections in file order. -/
theorem three_inputs :
    selected.val.map (fun x => (x.file.val,x.section.val)) = [(0,1),(1,1),(1,3)] ∧ selected.val.Nodup :=
  inputs selected_run

#print axioms inputs
#print axioms three_inputs
end bald_layout_bin_merge_finish.Two
