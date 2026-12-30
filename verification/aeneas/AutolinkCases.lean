import MachoAutolink

/-! What two options of an object ask for. -/
open Aeneas Aeneas.Std Result
open bald_macho_autolink
namespace AutolinkCases

def text (s : Str) : List Nat := s.val.map (·.val)
def shown : Asked → Bool × List Nat
  | .Library a => (false,text a)
  | .Framework a => (true,text a)

def words : Slice String := .from ["-lz","-framework","C"] (by simp; scalar_tac)

def found : Option (List (Bool × List Nat) × Bool) :=
  match (requests words).match with
  | .ok (v,b) => some (v.val.map shown,b)
  | _ => none

def AutolinkKind := found
def AutolinkEnd := found
end AutolinkCases
