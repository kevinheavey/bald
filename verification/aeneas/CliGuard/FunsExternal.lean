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

namespace CliGuard

def bald_args_spelling.gnu_prefix_collision := CliPrefix.gnu_prefix_collision
def bald_args_spelling.scan.joined_emulation := CliWidths.bald_args_spelling.scan.joined_emulation
def bald_args_spelling.scan.before_equals := CliPrefix.scan.before_equals
def bald_driver_options.scan.pe_arity := CliWidths.scan.pe_arity

end CliGuard
