import Std

/-! Shared specification for Aeneas checks and the linked-image proofs. -/

namespace Relr.Dynamic.Select.Mir

inductive Route where
  | original | drop | search
  deriving DecidableEq, Repr

def retain (used prior : Bool) := if used then (if prior then false else true) else false

def route (dynamic lld strong kept removed : Bool) : Route :=
  if !dynamic then .search
  else if lld then
    if !strong && removed then .drop else .search
  else if kept then .original else .search

def hit (found : Bool) := found
def version (lld indirect copied : Bool) := (if lld then true else (if indirect then false else (if copied then false else true)))
def importType (k : Nat) := (if k == 10 then 2 else k)
def refs (lld : Bool) := !lld
def accept (needed same : Bool) (ty : Nat) :=
  (if !needed then same else false) && ty != 0

end Relr.Dynamic.Select.Mir
