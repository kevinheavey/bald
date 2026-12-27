import ArgsPeGnu
import NativeArgv
import DriverCommandInitSlash
import DriverCommandInitChroot
import DriverCommandInitEmulation

/-! Operand projection at the GNU cut, after the environment and argv
adapters. Keep the entire translated native parse state, even when active.
D identifies the diagnostics reference and R the borrowed rejection slot.
The payload of Target::Inputs is never inspected by the GNU arm. -/
namespace DriverCommandInit
open bald_args_pe_gnu

inductive Target where
  | options | inputs | macho

structure Frame (D R : Type) where
  diagnostics : D
  program : Option String
  requested : Option Bool
  target : Target
  rejected : Option R
  defaultPe : Bool
  words : List String
  native : bald_native_argv.Parse
  selected : ParserDriver
  configured : Option String

/-- The seven arguments in Rust order. Unknown diagnostics, root and
remapping are observed only on paths where their containers are empty. -/
structure Call (D R : Type) where
  errors : D × List Unit
  options : Option String × Slash.Flags × ParserDriver
  native : bald_native_argv.Parse
  scriptRemap : Option Unit
  incremental : Option Bool
  rejected : Option R
  input : List String × Target × Option String

/-- Raw branch values observed before the call. Neither diagnostic setter
has run on the projected edge. -/
structure Reached (D R : Type) where
  pe : Bool
  elfSyntax : Bool
  driver : bald_args_pe_gnu.bald_driver_options.Driver
  lld : Bool
  elfLld : Bool
  fatal : Option Bool
  silent : Bool
  call : Call D R

end DriverCommandInit
