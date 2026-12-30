import OrphanNames
import OutputNames

/-! The name of the output section of `.text.main` is `.text`, by Bald's function and by the reference. -/
open Aeneas Aeneas.Std Result
open GnuNames bald_layout_bin_names
namespace OrphanNamesExample

/-- The names come from the proved functions. The object is no `crtbegin.o`. -/
def World : Type := Unit
instance : bald_layout_bin_names.Foreign World :=
  ⟨_root_.bald_layout_default_names.small_name,_root_.bald_layout_default_names.gnu_extra_output_name,_root_.bald_layout_default_names.output_name,fun _ => ok false⟩

def main : Slice Std.U8 := .from [46#u8,116#u8,101#u8,120#u8,116#u8,46#u8,109#u8,97#u8,105#u8,110#u8] (by simp; scalar_tac)

theorem example_title : ∃ called, default_orphan_name (toStr "") 62#u16 main ⟨true,false,false,false,false,false,true⟩ = ok called ∧ OutputNames.bytes called = LinkReserved.ascii ".text" := by
  have linked : OrphanNames.Linked World := ⟨rfl,rfl,rfl⟩
  obtain ⟨called,run,-⟩ := OrphanNames.orphan_exact linked (toStr "") main ⟨true,false,false,false,false,false,true⟩ rfl rfl fun _ => rfl
  have titled : OrphanNames.Titled called (OutputNames.bytes main) := ⟨World,_,toStr "",main,_,linked,rfl,rfl,fun _ => rfl,rfl,run⟩
  exact ⟨called,run,titled.exact.trans (by decide +kernel)⟩

#print axioms example_title
end OrphanNamesExample
