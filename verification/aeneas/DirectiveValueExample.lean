import DirectiveValues

/-! `/aligncomm:x,0x5`, which both linkers read. -/
open Aeneas Aeneas.Std Result bald_coff_directive_option
open ByteText (text)
namespace DirectiveValueExample

def value : Slice Std.U8 := .from [120#u8,44#u8,48#u8,120#u8,53#u8] (by scalar_tac)

/-- **Bald aligns `x` to 32 bytes.** -/
theorem read : ∃ x w, common_alignment value = ok (some (x,w)) ∧ text x.val = "x" ∧ w.val = 32 :=
  DirectiveValues.alignment_exact (word := "x") (n := 5) (by decide +kernel) (by decide)
#print axioms read
end DirectiveValueExample
