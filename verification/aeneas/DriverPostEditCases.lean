import ArgsTypes

open bald_args_types
open Aeneas.Std bald_args_elf bald_args_pe_gnu
namespace DriverPostEditCases

def PostEditGnu : Option Bool :=
  match (ParserDriver.lld_semantics .Gnu).match with
  | .ok b => some b
  | _ => none

def PostEditKind : Option Bool :=
  match (OutputKind.is_relocatable .Executable).match with
  | .ok b => some b
  | _ => none

end DriverPostEditCases
