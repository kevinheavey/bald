import LibraryReference
import LinkReferenceJob

/-! The usual places of libraries on x86-64. Both programs look there after the directories of the command. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command LinkReference.ScriptSource LibraryReference
namespace LibraryDirs

private theorem bytes (w : String) (h) : Bytes (toStr w h) w := by
  have back : ∀ x : UInt8, UInt8.ofNat (⟨x.toBitVec⟩ : Std.U8).val = x := fun x => UInt8.ofNat_toNat
  simp only [Bytes,toStr,Slice.from_val,List.map_map,Function.comp_def,ByteArray.toList_eq_data]
  exact (List.map_congr_left fun x _ => back x).trans (List.map_id _)

/-- Bald and the reference have the same places in the same order. -/
theorem system_dirs : ∃ a, bald_input_selection.x86_64_dirs = ok a ∧
    List.Forall₂ Bytes a.val ((standardDirs .x86).map (rooted "")) := by
  have names : (standardDirs .x86).map (rooted "") = ["/usr/local/lib/x86_64-linux-gnu","/lib/x86_64-linux-gnu",
      "/usr/lib/x86_64-linux-gnu","/usr/lib/x86_64-linux-gnu64","/usr/local/lib64","/lib64","/usr/lib64","/usr/local/lib",
      "/lib","/usr/lib","/usr/x86_64-linux-gnu/lib64","/usr/x86_64-linux-gnu/lib"] := by decide +kernel
  rw [names]
  refine ⟨_,rfl,?_⟩
  repeat' constructor
  all_goals exact bytes _ _

#print axioms system_dirs
end LibraryDirs
