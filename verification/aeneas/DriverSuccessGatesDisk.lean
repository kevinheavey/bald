import DriverSuccessGates
import DriverRefusalDiskCases

/-! Use the same entry lemma as the two refusal cases. In particular
the disk may contain unrelated readable files. -/
namespace LinkReference.Equivalence.DriverSuccessGates
open bald_undefined_diagnose DriverProductionRefusal
open DriverProductionObserve (Native Gates)
open DriverProductionRoot (Front calls)
open DriverDriveSites (Aux project)
open DriverFreshExits (argv)
open DriverScopeDisk (Scope)
open DriverDiagnosedBinder (Res)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {δ α β ε G P R D L : Type} [Foreign δ] [SharedTypes.Foreign α]
  [bald_resolve_shard_state.Foreign β] {i : BaldStage.Inner}
  {s : Readers i α δ β} {k : Carrier δ ε P R D}
  {r : Native (i.types α) ε G P R D L} {front : Front (i.types α)}
  {tail : LinkRoutes.Calls (i.types α)} {g : G} {pop : P}
  {p : DriverProductionObserve.Prepared (calls front tail) (r.settings g) (r.objects pop)}
  {j : Job δ} {z : Res δ} {fs : CoreLink.Files}

theorem Delivered.disk (h : Delivered s k r front tail g pop p j z)
    (root : Option String) (other : String → String) (aux : Aux ε G) (display : ε → String)
    (ready : aux.setup fs argv = .ok ()) (opened : r.expand fs argv = .ok g)
    (direct : aux.implicitArgs g = .ok () ∧ aux.member g = .ok g)
    (loaded : r.load g = .ok pop) (scope : Scope fs argv) :
    let n := native s k r
    let caller := project n
      (DriverDriveRefusal.install aux fs (DriverRefusalDisk.resolve root other) display) fs
    Gates caller pop (prepared s r front tail g pop p) ∧
      caller.run fs argv = r.checked (k.store pop (k.pack pop j) z (writeback z)) := by
  let n := native s k r
  let caller := project n
    (DriverDriveRefusal.install aux fs (DriverRefusalDisk.resolve root other) display) fs
  have start := DriverRefusalDisk.entry root other aux display n ready opened direct loaded scope
  exact Delivered.entry s k r front tail g pop p z h caller.run caller.expanded start

#print axioms Delivered.disk
end LinkReference.Equivalence.DriverSuccessGates
