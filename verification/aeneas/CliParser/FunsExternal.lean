module
public import CliParser.Types
public import CliArity.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Use the same GNU and PE name lookups as the operand scanner.
The parser and scanner also use the same emulation selection. -/
namespace bald_args_pe_gnu

class Resolve (model : outParam Type) where
  choose : bald_driver_options.ProgramDriver → Slice Str → Bool → Result (Option Str)

variable {σ : Type} [Resolve σ]

def bald_driver_options.scan.selected_emulation := Resolve.choose
def bald_driver_options.scan.pe_arity := CliWidths.scan.pe_arity
def bald_args_spelling.known_gnu_long_option := CliWidths.bald_args_spelling.known_gnu_long_option

end bald_args_pe_gnu
