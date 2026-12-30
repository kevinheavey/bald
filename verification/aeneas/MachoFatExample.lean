import MachoFatChoice
import Evaluate

/-! What `choose_reference` says about a universal file with two images for one processor. The second one's subtype has a flag. -/
open Aeneas Aeneas.Std Result bald_macho_fat
open LinkBytes (bytes)
namespace MachoFatExample
set_option maxRecDepth 100000

def file : List Std.U8 := ([0xca,0xfe,0xba,0xbe,0,0,0,2]++[0,0,0,1,0,0,0,5,0,0,0,48,0,0,0,1,0,0,0,0]++[0,0,0,1,0x80,0,0,2,0,0,0,49,0,0,0,1,0,0,0,0]++[7,8]).map fun n => ⟨BitVec.ofNat _ n⟩
def data : Slice Std.U8 := .from file (by rw [show file.length = 50 by decide +kernel]; scalar_tac)

/-- **Bald takes the image that the Lean linker's rule names**: the one with the subtype asked for, though another comes first. -/
theorem chosen : ∃ r, choose data .Fat32 2#usize ⟨1#i32,2#i32⟩ = ok (.Ok (some r)) ∧ (bytes data.val).extract r.1.val r.2.val = ⟨#[8]⟩ := by
  have data_ : data.val = file := Slice.from_val _ _
  have checks : (match MachoLink.Read.slices (bytes file) with
    | .ok all => all.toList.all (fun s => s.2.2.size != 0) && decide (((all.toList.find? fun s => s.1 = 1 ∧ s.2.1 % 2^24 = 2).or (all.toList.find? fun s => s.1 = 1)).map (·.2.2) = some ⟨#[8]⟩)
    | .error _ => false) = true := by decide +kernel
  cases e : MachoLink.Read.slices (bytes file) with
  | error => rw [e] at checks; cases checks
  | ok all =>
    rw [e] at checks
    simp only [Bool.and_eq_true,decide_eq_true_eq] at checks
    obtain ⟨r,run,same⟩ := MachoFatChoice.choose_reference data .Fat32 2#usize ⟨1#i32,2#i32⟩ (all := all)
      (by rw [data_]; exact ⟨fun e => absurd e (by decide +kernel),fun e => by cases e⟩) (by rw [data_]; decide +kernel) (by rw [data_]; decide +kernel)
      (by rw [data_]; exact e) fun s m => by simpa using List.all_eq_true.mp checks.1 s m
    have same := same.trans checks.2
    cases r with
    | none => cases same
    | some r => exact ⟨r,run,Option.some.inj same⟩
#print axioms chosen
end MachoFatExample
