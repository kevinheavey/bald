import DriverBinderQuiet
import DriverBinderQuietEdges
import DriverResolutionStateControls

/-! Guard reversals on the actual control programs. Exercise the public
specialization with both old callbacks deliberately changing a winner. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverBinderQuiet.Controls
open Aeneas.Control DriverResolutionState DriverResolutionState.Controls
open Control_bald_elf_common_policy Control_bald_resolve_dso_types
open DriverDiagLive.Controls
open private resolution from DriverDiagLiveControls
open private args unchanged changed hasWinner required identityWrites from DriverResolutionStateControls
attribute [local instance] instForeignUnit_driverDiagLiveControls instCallsUnit_driverDiagLiveControls

private def flipGuard (p : Program) (pc : Nat) : Program :=
  p.modify pc (Option.map fun block =>
    match block.exit with
    | .switch t [("true",yes),("false",no)] none =>
      { block with exit := .switch t [("true",no),("false",yes)] none }
    | _ => block)

private def trap : Predicate Unit := ⟨fun _ _ => fail .panic⟩
private def common := { resolution true with has_common := true }
private def cold : BinderCalls Unit := ⟨fun _ => changed,fun _ => changed,id⟩

#guard (short fn_bounds (.bounds none trap) false (resolution true) 5 0).isSome
#guard (short (flipGuard fn_bounds 2) (.bounds none trap) false (resolution true) 5 0).isNone
#guard (short fn_provides .provides false (resolution true) 3 0).isSome
#guard (short (flipGuard fn_provides 1) .provides false (resolution true) 3 0).isNone
#guard (short (flipGuard fn_provides 1) .provides false common 3 0).isSome
#guard (provides false common).isNone

-- A new write on the same return path must invalidate both certificates.
private def insertWrite (p : Program) (pc : Nat) (place : String) : Program :=
  p.modify pc (Option.map fun block =>
    { block with ops := .assign place "const true" :: block.ops })
#guard (short (insertWrite fn_bounds 4 "(*_2).has_common") (.bounds none trap)
  false (resolution true) 5 0).isNone
#guard (short (insertWrite fn_provides 35 "(*_1).has_common") .provides
  false (resolution true) 3 0).isNone

#guard hasWinner ((specialize (args true) trap cold).apply_common_provides common)
private def scripted := specialize { args true with script := some () } ⟨fun _ _ => ok false⟩ cold
#guard hasWinner (scripted.default_bounds (resolution true))

theorem installed :
    finishState (specialize (args true) trap { cold with install := fun _ => changed })
      (resolution true) = some changed :=
  throughProvides _ _ _ _ rfl rfl rfl

theorem positive :
    fromBinder true false (specialize (args true) trap cold) unchanged (args true)
      (resolution true) = some (resolution true) :=
  (DriverBinderQuiet.ordinary_resolution_preserved true false trap cold unchanged (args true)
    (resolution true) (resolution true) (resolution true) rfl (by decide) rfl rfl
    (identityWrites fun _ => .inl rfl) (fun _ => rfl) rfl (identityWrites fun _ => .inl rfl)
    rfl rfl required () rfl rfl rfl rfl rfl rfl).1

private def refused (weak : Bool) : Option Bool := do
  let r ← fromBinder true false (specialize (args weak) trap cold) unchanged (args weak) (resolution weak)
  match (diagnose_live_undefined .alone () r (args weak)).match with
  | .ok (.Err _,_,_) => some true
  | .ok (.Ok _,_,_) => some false
  | _ => none

#guard !hasWinner (resolution true)
#guard hasWinner changed
#guard refused true == some false
#guard refused false == some true

#print axioms installed
#print axioms positive
end bald_undefined_diagnose.DriverBinderQuiet.Controls
