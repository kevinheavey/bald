import ArgsParser

open Aeneas Aeneas.Std Result bald_args_parser
namespace DriverParseFrontControls

def IgnoredOutput : Option Bool :=
  match (bald_args_pe_gnu.switch.ignore_in_relink (toStr "-o")).match with
  | .ok b => some b
  | _ => none

end DriverParseFrontControls
