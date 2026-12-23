import AtomicWrite

/-! Publish with chosen outcomes. The guard is the unit value. -/
open Aeneas Aeneas.Std Result
open bald_atomic_write
namespace PublishCases

abbrev Outcome := core.result.Result Unit Nat

/-- A call that gives its closure. -/
def gives {A B : Type} : core.ops.function.FnOnce B A B := { call_once := fun b _ => ok b }

def shown (r : Result Outcome) : Option (Option Nat) :=
  match r.match with
  | .ok (.Ok _) => some none
  | .ok (.Err e) => some (some e)
  | _ => none

/-- The error of each step is a number. A disarmed guard panics if `disarm` is false. -/
def run (exchange : Bool) (write : Outcome) (regular : core.result.Result Bool Nat) (swap rename : Outcome) (disarm : Bool) : Option (Option Nat) :=
  let off : Unit → Result Unit := fun _ => if disarm then ok () else fail .panic
  let guard : RenameSource Unit :=
    { disarm := off, publish_by_rename := fun I t r => RenameSource.publish_by_rename.default ⟨off,fun _ _ _ => fail .panic⟩ I t r }
  shown (publish exchange guard gives gives gives gives gives (.Ok ()) (write,()) regular swap () rename)

def PublishWrite := run false (.Err 1) (.Ok true) (.Ok ()) (.Ok ()) true
def PublishRename := run false (.Ok ()) (.Ok true) (.Ok ()) (.Err 4) true
def PublishDisarm := run false (.Ok ()) (.Ok true) (.Ok ()) (.Ok ()) false
def PublishRegular := run true (.Ok ()) (.Ok false) (.Ok ()) (.Err 4) true
def PublishFallback := run true (.Ok ()) (.Ok true) (.Err 3) (.Ok ()) true

end PublishCases
