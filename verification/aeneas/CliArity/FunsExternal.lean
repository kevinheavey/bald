module
public import CliArity.Types
public import CliScan
@[expose] public section

/-! Supply the translated shared vocabulary and emulation lookup. Keep
only the results of the remaining table searches as parameters, including
the PE spelling expanded through the GNU abbreviation rules. -/
open Aeneas Aeneas.Std Result

namespace CliWidths

class Tables (model : outParam Type) where
  known : Str → Bool
  aliasLong : Str → Bool
  gnu : Str → Option Std.Usize
  native : Bool → Str → Option (Std.Usize × Std.U8)
  extension : Driver → Str → Bool
  exact : Driver → Str → Option (Std.Usize × Std.U8)
  pe : Driver → Str → Option Str → Option Std.Usize

variable {σ : Type} [Tables σ]

def bald_args_spelling.scan.joined_emulation :=
  bald_driver_options.bald_args_spelling.scan.joined_emulation

def bald_args_spelling.known_gnu_long_option (s : Str) := ok (Tables.known s)
def bald_args_spelling.scan.parsed_long_alias (s : Str) := ok (Tables.aliasLong s)
def bald_args_spelling.scan.gnu_operands (s : Str) := ok (Tables.gnu s)
def scan.native_exact (coff : Bool) (s : Str) := ok (Tables.native coff s)
def scan.native_operand (d : Driver) (s : Str) := ok (Tables.extension d s)
def scan.table_exact (d : Driver) (s : Str) := ok (Tables.exact d s)
def scan.pe_operands (d : Driver) (s : Str) (next : Option Str) := ok (Tables.pe d s next)

end CliWidths
