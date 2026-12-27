import ElfSectionEdits

open Aeneas Aeneas.Std Result bald_elf_section_edits.bald_section_class.features
namespace DriverSectionEditsStateCases

def SectionEditsGNU : List (Option Bool) :=
  [0#u16, 1#u16, 2#u16, 3#u16].map fun flags =>
    match (SectionFeatures.has_excluded flags false).match with
    | .ok b => some b
    | _ => none

end DriverSectionEditsStateCases
