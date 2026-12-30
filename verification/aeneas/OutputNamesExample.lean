import OutputNames

/-! `.text.main` goes to `.text`. -/
open Aeneas Aeneas.Std Result bald_layout_default_names
namespace OutputNamesExample
open OutputNames
open LinkReserved (ascii)

def main : Slice Std.U8 := .from [46#u8,116#u8,101#u8,120#u8,116#u8,46#u8,109#u8,97#u8,105#u8,110#u8] (by simp; scalar_tac)

theorem example_name : ∃ s, output_name main = ok s ∧ bytes s = ascii ".text" := by
  obtain ⟨s,run,is⟩ := output_name_exact main (by decide +kernel)
  exact ⟨s,run,is.trans (by decide +kernel)⟩

#print axioms example_name
end OutputNamesExample
