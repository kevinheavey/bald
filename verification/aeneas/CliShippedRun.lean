import CliShipped
import CliValidateRefines
import CliArityRefines

/-! Specialize the parser's lookup and count decisions to the actual
generated tables, for any of the eight driver grammars. -/
open Aeneas Aeneas.Std Result CliWidths CliNumeric
namespace CliShipped
local instance : Tables Release := released

theorem validateWord (d : Driver) (w : Str) (h : AsciiEdges w) :
    validate d w = ok (Check.verdict d w) :=
  Check.classify d w h

theorem countOperands (d : Driver) (w : Str) (next : Option Str)
    (head : AsciiEdges w) (tail : ∀ v ∈ next, AsciiEdges v) :
    scan.operand_count d w next = ok (arity d w next) :=
  dispatch d w next head tail

end CliShipped
