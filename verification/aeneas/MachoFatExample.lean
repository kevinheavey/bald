import MachoFatDylib
import MachoFatCases
import Evaluate

/-! What `dylib_slice_ok` says about the universal file of `MachoFatCases`. -/
open Aeneas Aeneas.Std Result bald_macho_fat MachoFatDylib MachoFatCases
open LinkBytes (bytes)
namespace MachoFatExample
set_option maxRecDepth 100000

def title : Str := (Evaluate.text "a").deref
set_option maxHeartbeats 0 in
run_def found : dylib_slice false title file2 0x0100000c#i32 none

/-- **Both take the image for arm64**, though the one for arm64e comes first. -/
theorem chosen : MachoLink.Read.choose .arm64 (bytes two) = .ok (bytes found.val) ∧ found.val = two.extract 132 164 := by
  have file_ : file2.val = two := Slice.from_val _ _
  have some_ : (match MachoLink.Read.choose .arm64 (bytes two) with | .ok b => (match MachoLink.Read.readHeader b with | .ok _ => true | .error _ => false) | .error _ => false) = true := by decide +kernel
  have all_ : (match MachoLink.Read.slices (bytes two) with | .ok all => all.toList.all fun s => s.2.2.size != 0 && (s.1 != 0x0100000c || s.2.1 % 2^24 == 0 || s.2.1 % 2^24 == 2) | .error _ => false) = true := by decide +kernel
  refine ⟨?_,by decide +kernel⟩
  cases e : MachoLink.Read.choose .arm64 (bytes two) with
  | error => rw [e] at some_; cases some_
  | ok b =>
    rw [e] at some_
    simp only at some_
    cases h : MachoLink.Read.readHeader b with
    | error => rw [h] at some_; cases some_
    | ok =>
      refine congrArg Except.ok (dylib_slice_ok (arch := .arm64) ⟨rfl,fun _ h => by cases h⟩ found_run (by rw [file_]; exact e) h fun _ all e s m => ?_).symm
      rw [file_] at e
      rw [e] at all_
      have := List.all_eq_true.mp all_ s m
      simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,ne_eq] at this
      exact ⟨this.1,fun c => by have := this.2; omega⟩
#print axioms chosen
end MachoFatExample
