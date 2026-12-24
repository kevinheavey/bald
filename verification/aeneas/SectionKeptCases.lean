import InputDecompress

/-! An unloaded section, a loaded one, and both with SHF_COMPRESSED. -/
open Aeneas Aeneas.Std Result
namespace SectionKeptCases

def SectionLoaded : Option (List Bool) :=
  [0#u64,2#u64,0x800#u64,0x802#u64].mapM fun flags => match (bald_input_decompress.sections.kept flags).match with
    | .ok b => some b
    | _ => none

end SectionKeptCases
