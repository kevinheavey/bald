import DriverDriveImplicitRows

namespace LinkReference.Equivalence.DriverDriveImplicit
open Aeneas.Control Data
open Control_bald_args_script Control_bald_fast_relink_probe Control_bald_elf_driver

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Read the named constructor as well as checking the numbered operand
row. Only the two nullary payloads used here are decoded. -/
def payload (p : Program) (pc : Nat) (localName : String) : Option String := do
  let b ← p[pc]?.join
  let .assign dst value :: .assign "_0" result :: _ := b.ops | none
  guard (dst == localName && result == "core::result::Result::Ok { _0: move " ++ dst ++ " }")
  [replayNone, optTag false].find? (fun tag => value == tag ++ " {  }")

def bindings := "bald_args_implicit_directives::Replay::Bindings"

theorem replayReturn :
    replayPath data_fn_replay true false = true ∧ payload fn_replay 7 "_13" = some replayNone :=
  by decide +kernel

theorem mutateReturn : mutatePath data_fn_mutate true replayNone false = true ∧
    Data.at? data_fn_mutate 6 "_13" = some (.use (.bool false)) := by decide +kernel

theorem clearReturn : forPath data_fn_applyFor replayNone = true ∧
    payload fn_applyFor 2 "_7" = some (optTag false) := by decide +kernel

theorem markReturn : noCache data_fn_mark false = true ∧
    removeSide data_fn_mark true false = true := by decide +kernel

theorem vetoReturn : vetoPath data_fn_veto false = true := by decide +kernel

theorem scriptsReturn : scriptsPath data_fn_scripts false true false = true ∧
    (fn_scripts[52]?.join.map (fun b => b.ops.take 2)) =
      some [.assign "_66" "move _29", .assign "_0" "core::result::Result::Ok { _0: move _66 }"] :=
  by decide +kernel

theorem viewReturn : scriptedPath data_fn_scripted = true ∧
    unchangedPath data_fn_unchanged = true ∧ viewPath data_fn_view = true := by decide +kernel

#print axioms replayReturn
#print axioms mutateReturn
#print axioms clearReturn
#print axioms markReturn
#print axioms vetoReturn
#print axioms scriptsReturn
#print axioms viewReturn

end LinkReference.Equivalence.DriverDriveImplicit
