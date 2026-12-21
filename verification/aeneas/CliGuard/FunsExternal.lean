module
public import CliGuard.Types
public import CliArity.Funs
@[expose] public section

/-! Use the same eight driver vocabularies as operand counting. -/
namespace CliGuard.bald_driver_options
open Aeneas.Std

def grammar : Driver → CliWidths.Driver
  | .Native => .Native
  | .Ld => .Ld
  | .Gnu => .Gnu
  | .GnuPe => .GnuPe
  | .Macho => .Macho
  | .Elf => .Elf
  | .Coff => .Coff
  | .Mingw => .Mingw

variable {σ : Type} [CliWidths.Tables σ]

def validate (d : Driver) (arg : Str) := CliWidths.validate (grammar d) arg

end CliGuard.bald_driver_options
