import ArgsParsePe

/-! The names of short exclusion lists. -/
open Aeneas Aeneas.Std Result bald_args_parse_pe
namespace PeExclusionCases

/-- The lengths of the first name and of what follows it. -/
def first (lld : Bool) (list : Str) : Option (Option (Nat × Nat)) :=
  match (do let seps ← exclusion_separators lld; bald_args_words.list.next_name list seps).match with
  | .ok r => some (r.map fun (a,b) => ((Slice.val a).length,(Slice.val b).length))
  | _ => none

def ExclusionDriver := (first true (toStr "a:b,c"),first false (toStr "a:b,c"))
def ExclusionTrim := first false (toStr ":,ab,c")
def ExclusionLast := first true (toStr "abc")

end PeExclusionCases
