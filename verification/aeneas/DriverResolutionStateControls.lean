import DriverResolutionState
import DriverDiagLiveControls
import Batteries.Tactic.OpenPrivate

/-! Reuse the x86-64 PC32 fixture, with GC off and the same reporting
policy in both cases. These are witnesses for the projected contracts,
not proofs of the four mutable callee bodies. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverResolutionState.Controls
open DriverPositiveDiag DriverDiagLive.Controls
open private inputs resolution from DriverDiagLiveControls
attribute [local instance] instForeignUnit_driverDiagLiveControls instCallsUnit_driverDiagLiveControls

private def args (weak : Bool) : UndefinedDiagnosticInputs (σ := Unit) :=
  { inputs false weak with gc_sections := false }

private def finish : BinderCalls Unit := ⟨id,id,id⟩

private def unchanged : ProjectedCalls Unit :=
  ⟨fun _ => some,fun _ => some,
    fun _ shared script r => match shared, script with
      | false, some none => some r
      | _, _ => none,
    fun _ => some,fun _ mask _ => if mask.isNone then some () else none⟩

private theorem required : EmptyRequired Unit := by
  intro _ _ _ _
  rfl

private theorem identityWrites {edit} (same : ∀ g, edit g g) :
    Writes (σ := Unit) edit (resolution true) (resolution true) :=
  ⟨rfl,rfl,fun _ g atG => ⟨g,atG,same g⟩⟩

theorem positive :
    diagnose_live_undefined .alone () (resolution true) (args true) =
      ok (.Ok (),resolution true,fun later => { resolution true with file_globals := later.file_globals }) :=
  (ordinary_resolution_preserved true false finish unchanged (args true) (resolution true) (resolution true)
    (resolution true) rfl (by decide) rfl rfl rfl rfl (identityWrites fun _ => .inl rfl) (fun _ => rfl)
    rfl (identityWrites fun _ => .inl rfl) rfl rfl required () rfl rfl rfl rfl rfl rfl).2.2.2.2

private def refused (weak : Bool) : Option Bool := do
  let res ← fromBinder true false finish unchanged (args weak) (resolution weak)
  match (diagnose_live_undefined .alone () res (args weak)).match with
  | .ok (.Err _,_,_) => some true
  | .ok (.Ok _,_,_) => some false
  | _ => none

#guard refused true == some false
#guard refused false == some true
#guard !ready (resolution false)

-- No COMMON at the binder does not by itself skip discard_common.
private def rejecting := { unchanged with discard_common := fun _ _ => none }
#guard ((route true false).bind (fun sites => atDiagnosis rejecting (args true) sites (resolution true))).isNone
#guard ((route false false).bind (fun sites => atDiagnosis rejecting (args true) sites (resolution true))).isSome

-- A nonidentity footprint witness. Restoration overwrites a weak slot,
-- and the dynamic and LTO calls must receive the new section definition.
private def winner : bald_resolve_types.Global (σ := Unit) :=
  { (resolution true).globals.val.head (by decide) with
    «def» := .Section ⟨0#u32,1#u32⟩, rank := 3#u8, visibility := 2#u8 }

private def changed : bald_resolve_types.Resolution (σ := Unit) :=
  { resolution true with globals := alloc.vec.Vec.from [winner] (by scalar_tac) }

private def hasWinner (r : bald_resolve_types.Resolution (σ := Unit)) : Bool :=
  match r.globals.val with
  | [g] => match g.def with | .Section _ => g.rank == 3#u8 && g.visibility == 2#u8 | _ => false
  | _ => false

private def restoring : ProjectedCalls Unit :=
  { unchanged with
    check_script_discarded_references := fun _ _ _ _ => some changed
    bind := fun _ r => if hasWinner r then some r else none
    check := fun _ _ r => if hasWinner r then some () else none }

theorem restored :
    fromBinder true false finish restoring (args true) (resolution true) =
      some changed ∧ Writes OrdinaryWrite (resolution true) changed := by
  have writes : Writes RestoreWrite (resolution true) changed := by
    refine ⟨rfl,rfl,?_⟩
    intro i g atG
    cases i with
    | zero =>
      have eq : winner = g := Option.some.inj atG
      subst g
      exact ⟨_,rfl,.inr ⟨.inl rfl,⟨0#u32,1#u32⟩,2#u8,rfl⟩⟩
    | succ n => exact absurd (show (none : Option _) = some g from atG) (by simp)
  have result := ordinary_resolution_preserved true false finish restoring (args true)
    (resolution true) (resolution true) changed rfl (by decide) rfl rfl rfl rfl
    (identityWrites fun _ => .inl rfl) (fun _ => rfl) rfl writes rfl rfl required ()
    rfl rfl rfl rfl rfl rfl
  exact ⟨result.1,result.2.1⟩

#guard !hasWinner (resolution true)
#guard hasWinner changed
#print axioms restored
#print axioms positive
end bald_undefined_diagnose.DriverResolutionState.Controls
