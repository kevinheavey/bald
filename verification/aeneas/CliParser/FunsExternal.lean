module
public import CliParser.Types
public import CliArity.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Use the same GNU table as the operand scanner and a separate PE name lookup.
The parser and scanner also use the same emulation selection. -/
namespace bald_args_pe_gnu

class Resolve (model : outParam Type) where
  choose : bald_driver_options.ProgramDriver → Slice Str → Bool → Result (Option Str)

variable {σ : Type} [Resolve σ] {τ : Type} [CliWidths.Tables τ]

def bald_driver_options.scan.selected_emulation := Resolve.choose
def bald_driver_options.scan.pe_arity (s : Str) := ok (CliWidths.Tables.peExact s)
def bald_args_spelling.known_gnu_long_option := CliWidths.bald_args_spelling.known_gnu_long_option

end bald_args_pe_gnu
