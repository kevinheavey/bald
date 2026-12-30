import PeDefinition

/-! The statements of some definition files, as lists of words. -/
open Aeneas Aeneas.Std Result bald_pe_definition
namespace DefinitionCases

private def bytes (s : String) : Slice Std.U8 :=
  let l := s.toList.map fun c => (⟨BitVec.ofNat 8 c.toNat⟩ : Std.U8)
  if h : l.length ≤ Std.Usize.max then .from l h else .from [] (by simp)

private def word (t : Std.Usize × Token) : String := match t.2 with
  | .Word s q => (if q then "'" else "") ++ String.ofList ((show Slice Std.U8 from s).val.map fun (b : Std.U8) => Char.ofNat b.val)
  | .Equal => "="
  | .EqualEqual => "=="
  | .Comma => ","

private def read (s : String) : List (List String) := match (statements.read (toStr "a.def") (bytes s) false).match with
  | .ok (.Ok l) => l.val.map fun b => b.val.map word
  | _ => [["none"]]

/-- Words end at a semicolon, and `DATA` starts no statement among exports. -/
def FileWords : List (List String) := read "EXPORTS f;x\n g==h DATA\nk=\"a b\"\nVERSION 1.2"

/-- A quotation mark inside a word is part of it. -/
def FileQuotes : List (List String) := read "NAME a\"b\nDATA \"DATA\""

end DefinitionCases
