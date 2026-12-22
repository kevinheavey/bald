import ValidateProvider

/-! A hidden compatibility entry and a visible default entry. -/
open Aeneas Aeneas.Std Result bald_validate_provider
namespace VersionChoiceCases

abbrev Item := Nat × Option Std.U16

def items : core.iter.traits.iterator.Iterator (List Item) Item where
  next
    | [] => ok (none,[])
    | x :: rest => ok (some x,rest)

def pick (l : List Item) : Option (Option Nat) :=
  match (lookup.select items l).match with
  | .ok (.Ok r) => some r
  | _ => none

def VersionTwo := pick [(1,some 32770#u16),(2,some 5#u16)]
def VersionHidden := pick [(1,some 32771#u16),(2,some 5#u16)]
def VersionOrder := pick [(1,some 5#u16),(2,some 2#u16)]

end VersionChoiceCases
