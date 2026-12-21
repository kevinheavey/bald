module
public import CliGnu.Types
public import CliScan
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Reuse the translated dash rules and the first-equals scan. The
abbreviation search supplies a possible expanded GNU name, without
dashes or the value. A failed or ambiguous search supplies none. -/
namespace CliGnu

class Expansion (model : outParam Type) where
  expand : Str → Option Str

def scan.gnu_expansion {σ : Type} [Expansion σ] (s : Str) := ok (Expansion.expand s)
def short_with_one_dash := bald_driver_options.bald_args_spelling.short_with_one_dash
def scan.before_equals := bald_driver_options.bald_args_spelling.scan.before_equals

end CliGnu
