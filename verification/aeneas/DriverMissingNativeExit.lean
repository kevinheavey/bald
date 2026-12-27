import DriverDriveRefusalScope
import DriverMissingNativeControl

/-! Keep a native error, including its opaque payload, through both
caller equations. The serial translation's Unit is never used to
construct an error of the driver's type. -/
namespace LinkReference.Equivalence.DriverMissingNative
open DriverProductionObserve DriverProductionRoot
open DriverGnuDomain.MissingPair (files)
open DriverFreshExits (argv)
open Aeneas.Control (Returns)
open Control_bald_elf_finish_resolution (fn_run)

variable {T : LinkRoutes.Types} {ε G P R D L : Type}

/-- The payload in transit, respectively in the diagnostic result, local
672, local 749, or the enclosing Err. A misplaced write invalidates it. -/
inductive Location where
  | result | localError | outgoing | returned
  deriving DecidableEq

def transfer (e : ε) : Option (Location × ε) → Move → Option (Location × ε)
  | none, .call => some (.result,e)
  | some (.result,v), .take => some (.localError,v)
  | some (.localError,v), .forward => some (.outgoing,v)
  | some (.outgoing,v), .wrap => some (.returned,v)
  | _, _ => none

theorem transports (e : ε) (w : List Move) (normal : Returns fn_run errorView w) :
    w.foldl (transfer e) none = some (.returned,e) := by
  rw [(errorMoves w).mp normal]
  rfl

theorem reachable : Returns fn_run errorView moves := (errorMoves moves).mpr rfl

#guard ([Move.call,.forward,.take,.wrap].foldl (transfer ()) none).isNone
#guard ([Move.call,.take,.unexpected,.forward,.wrap].foldl (transfer ()) none).isNone

variable (s : DriverDriveSites.Aux ε G) (resolve : String → String) (display : ε → String)
  (r : Native T ε G P R D L)

abbrev caller := DriverDriveSites.project r (DriverDriveRefusal.install s files resolve display) files

/-- Interface for a native return such as DriverRefusalJob.native.
The run uses the very same expanded batch and loaded population. -/
theorem propagate {front : Front T} {tail : LinkRoutes.Calls T}
    {g : G} {pop : P} {a : R} {e : ε}
    {p : DriverProductionObserve.Prepared (calls front tail) (r.settings g) (r.objects pop)}
    (entry : Entry (caller s resolve display r) files argv g pop)
    (gates : Gates r pop p) (bound : r.bind pop = .ok a) (bad : r.diagnose pop a = .error e) :
    let native := caller s resolve display r
    r.finish pop = .error e ∧ native.expanded g = .error e ∧ native.run files argv = .error e ∧
    ∀ w, Returns fn_run errorView w → w.foldl (transfer e) none = some (.returned,e) := by
  have expanded := DriverDriveRefusal.missing s resolve display r (g := g) entry.loaded gates a bound e bad
  have run : (caller s resolve display r).run files argv = .error e := by
    rw [entry.run,entry.opened]
    exact expanded
  exact ⟨entry.result.symm.trans run,expanded,run,transports e⟩

#print axioms reachable
#print axioms transports
#print axioms propagate
end LinkReference.Equivalence.DriverMissingNative
