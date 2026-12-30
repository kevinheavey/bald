import SymbolPattern

/-! Whether patterns match names, one pattern of each kind. -/
open Aeneas Aeneas.Std Result bald_symbol_pattern
namespace SymbolPatternCases

/-- The bytes of a short text. -/
def text (s : String) (h : s.length ≤ 64 := by decide) : Slice Std.U8 :=
  .from (s.toList.map fun c => UScalar.ofNatCore (c.toNat % 256) (Nat.mod_lt _ (by decide))) (by rw [List.length_map,String.length_toList]; exact h.trans (by scalar_tac))

/-- Whether a pattern, read as GNU ld reads it, matches some names. -/
def asks (pat : Slice Std.U8) (names : List (Slice Std.U8)) : List (Option Bool) :=
  names.map fun n => match (do let p ← Pattern.parse pat; Pattern.matches p n).match with
    | .ok b => some b
    | _ => none

/-- Whether a pattern of this kind matches one name. -/
def ask (read : Result Pattern) (n : Slice Std.U8) : Option Bool :=
  match (do let p ← read; Pattern.matches p n).match with
    | .ok b => some b
    | _ => none

/-- The patterns here are not those of LLVM. -/
instance : Foreign Unit where
  function0 _ := fail .undef

def ClassRange := asks (text "[a-c]x") [text "bx",text "dx"]
def ClassOpen := asks (text "[\\[a-") [text "[[a-"]
def ClassName := asks (text "[[:z:]]") [text "z]"]
def ClassSymbol := asks (text "[x[.ab.]c]") [text "x"]
def StarBack := asks (text "a*[b]") [text "axb"]
def PatternPrefix := asks (text "ab*") [text "abc"]
def StarSearch := asks (text "*ab*ab*") [text "xab"]
def PatternEscape := asks (text "fo\\o") [text "foo"]
def PatternOwned := ask (Pattern.parse_owned "fo\\o") (text "foo")
def PatternQuoted := ask (Pattern.exact_bytes (σ := Unit) (text "a*")) (text "ab")
end SymbolPatternCases
