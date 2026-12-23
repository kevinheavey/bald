import ArgsPeOptions

/-! `/dll` selects a DLL whatever was selected before, and is remembered by its spelling. -/
open Aeneas Aeneas.Std Result bald_args_pe_options
namespace PeDll

abbrev Mode := bald_args_output_mode.OutputMode

/-- The other two requests keep their values. -/
theorem dll_selected (option : Option Str) (mode : Mode) (before : bald_args_output_mode.Requests)
    (h : bald_args_output_mode.OutputMode.requests mode = ok before) :
    ∃ after, pe.select_dll option mode = ok (some (toStr "/dll"),after) ∧
      bald_args_output_mode.OutputMode.requests after = ok {before with shared := true} := by
  rcases mode with (b | b | _ | b) | p | r | p <;>
    simp [bald_args_output_mode.OutputMode.requests,bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_shared,
      bald_args_elf.OutputKind.is_pie,bald_args_elf.OutputKind.is_relocatable] at h <;>
    subst h <;>
    simp [pe.select_dll,bald_args_output_mode.OutputMode.set_platform_shared,bald_args_output_mode.OutputMode.platform,
      bald_args_output_mode.OutputMode.requests,bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_shared,
      bald_args_elf.OutputKind.is_pie,bald_args_elf.OutputKind.is_relocatable,bald_args_output_mode.OutputMode.saw_shared,
      bald_args_output_mode.Gnu.was_shared,bald_args_output_mode.OutputMode.lld]

#print axioms dll_selected
end PeDll
