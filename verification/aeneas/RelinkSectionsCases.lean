import Elf64Uncopied

/-! A request for a library is not a section that a patch follows. -/
open Aeneas Aeneas.Std Result bald_elf64_uncopied
namespace RelinkSectionsCases

def RelinkDeplibs : Option Bool :=
  match (patched 0x6fff4c04#u32).match with
  | .ok known => some known
  | _ => none

end RelinkSectionsCases
