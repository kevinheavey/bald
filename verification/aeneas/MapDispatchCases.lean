import ElfMap

/-! Map output with chosen outcomes. -/
open Aeneas Aeneas.Std Result
open bald_elf_map
namespace MapDispatchCases

/-- A call that gives its closure. -/
def gives {A B : Type} : core.ops.function.FnOnce B A B := { call_once := fun b _ => ok b }

abbrev Outcome := core.result.Result Unit Nat

/-- The error of each destination is a number. -/
def run (path : Option (List Std.U8)) (print lld : Bool) (table : Nat) (file stdout : Outcome) : Option (Option Nat) :=
  let refs : Slice Nat := .from (List.replicate (min table 1) 7) (by simp; scalar_tac)
  match (output.dispatch_parts (T := Slice Nat) ⟨fun m => ok m⟩ gives gives gives (path,print) lld refs refs file stdout).match with
  | .ok (.Ok _) => some none
  | .ok (.Err e) => some (some e)
  | _ => none

def MapFileFirst := run (some []) true false 0 (.Err 1) (.Err 2)
def MapTable := run none false false 1 (.Err 1) (.Err 2)
def MapPrinted := run (some []) true true 0 (.Ok ()) (.Err 2)

end MapDispatchCases
