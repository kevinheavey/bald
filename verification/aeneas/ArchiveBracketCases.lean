import ArgsBrackets

/-! Single brackets from chosen states. -/
open Aeneas Aeneas.Std Result bald_args_brackets
namespace ArchiveBracketCases

def gnu (depth ordinal : Std.U32) (coff : Option Bool) : InputGroups :=
  { grouping := .Gnu depth, ordinal, coff_lazy := coff,
    lld := { position := .Outside, first_error := none, lib_open := false, lib_error := none } }

/-- The depth, group number and laziness after one bracket. -/
def after (s : InputGroups) (e : Bracket) : Option (Nat × Nat × Bool) :=
  match (do let (_,t) ← InputGroups.advance s e; let l ← InputGroups.lazy t; ok (t,l) : Result _).match with
  | .ok (t,l) => match t.grouping with
    | .Gnu depth => some (depth.val,t.ordinal.val,l)
    | .Lld => none
  | _ => none

def BracketCoffLazy := after (gnu 0#u32 3#u32 (some true)) .EndLib
def BracketLibGroup := after (gnu 0#u32 3#u32 none) .StartLib
def BracketInnerLib := after (gnu 1#u32 3#u32 none) .StartLib
def BracketInnerEnd := after (gnu 2#u32 3#u32 none) .EndGroup

end ArchiveBracketCases
