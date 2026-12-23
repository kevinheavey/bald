import DsoSelectionPolicy

/-! Three required names, of which only the second is defined. Names are told apart by their length. -/
open Aeneas Aeneas.Std Result
open bald_dso_selection_policy
namespace RequiredNamesCases

private def text (n : Nat) : Str := .from (List.replicate (min n 3) 97#u8) (by simp; scalar_tac)

private def names : core.iter.traits.double_ended.DoubleEndedIterator (List Str) Str where
  iteratorInst := { next := fun xs => ok (xs.head?,xs.tail) }
  next_back := fun xs => ok (xs.getLast?,xs.dropLast)

private def test : core.ops.function.FnMut Unit Str Bool where
  FnOnceInst := { call_once := fun _ s => ok (s.val.length == 2) }
  call_mut := fun _ s => ok (s.val.length == 2,())

private def tell : core.ops.function.FnMut (List Nat) Str Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut := fun w s => ok ((),w ++ [s.val.length])

instance : Foreign Unit := ⟨Unit⟩

/-- Whether the link succeeds, and the lengths of the reported names. -/
def RequiredOrder : Option (Bool × List Nat) :=
  match (required.visit_missing names test tell [text 1,text 2,text 3] () false []).match with
  | .ok (accepted,w) => some (accepted,w)
  | _ => none

/-- A definition in a library that is not kept. -/
def RequiredProvider : Option Bool :=
  match (required.satisfied (T0 := Unit) ⟨fun _ _ => ok false⟩ (some (.Dynamic () 0#u8 0#u64 false)) ()).match with
  | .ok b => some b
  | _ => none

end RequiredNamesCases
