import LtoSessionWire

/-! A batch of numbers whose claim fails with the number itself, except 1. -/
open Aeneas Aeneas.Std Result bald_lto_session_wire
namespace SessionDrainCases

def frames : core.iter.traits.iterator.Iterator (List (core.result.Result Nat Nat)) (core.result.Result Nat Nat) where
  next
    | [] => ok (none,[])
    | x :: rest => ok (some x,rest)

def claim (n : Nat) : core.result.Result Unit Nat := if n = 1 then .Ok () else .Err n

def claims : core.ops.function.FnMut Unit Nat (core.result.Result Unit Nat) where
  FnOnceInst := ⟨fun _ n => ok (claim n)⟩
  call_mut _ n := ok (claim n,())

/-- The number of the error, or 0 on success. -/
def drain (l : List (core.result.Result Nat Nat)) : Option Nat :=
  match (drain_batch frames claims (.Ok ()) l ()).match with
  | .ok (.Ok _) => some 0
  | .ok (.Err e) => some e
  | _ => none

def DrainStop := drain [.Ok 1,.Ok 2,.Err 3]
def DrainClaims := drain [.Ok 2,.Ok 1]

end SessionDrainCases
