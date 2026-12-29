import DriverExistingSetupEntry
import DriverScopeDiskClaim

/-! Factor setup out of the original disk claim without restricting Scope.
Success is mandatory on .caller. On the two negative inputs a setup
error already yields no image, though it need not be the right diagnostic. -/
namespace LinkReference.Equivalence.DriverExistingSetup
open CoreLink (Files)
open DriverProductionObserve (Native)
open DriverDriveSites (Aux)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads Scope)
open DriverUnifiedScope (InputKind)
open DriverSetupEntry (View)
open DriverEntryExisting (before)
open DriverGnuDomain
open DriverPositiveExample

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {T : LinkRoutes.Types} {ε H X Stage G C E U P R D L : Type}
  {d : Files} {k : InputKind}
  (io : IOAt ε H X Stage) (tx : X) (estimate : Option UInt64) (mode : Bool)
  (s : Aux ε G) (v : G → View C E U H X)
  (root : Option String) (other : String → String) (display : ε → String)
  (r : Native T ε G P R D L)

local notation "u" => caller io tx estimate mode s v root other display r

/-- The remaining native operations. Even a member transformation or
a failed implicit argument fallback is allowed here. -/
def after (disk : Files) (handle : Option H) :=
  (r.expand disk argv).bind fun a =>
    (implicitSite tx s v handle a).bind fun _ =>
      (s.member a).bind fun b => (r.load b).bind r.finish

theorem run (read : Reads d k) :
    (u).run d argv = (before (atDisk io tx d) d).bind (after tx s v r d) := by
  have same : (u).expanded d = fun a => (r.load a).bind r.finish :=
    funext (inner io tx estimate mode s v root other display r read)
  rw [outer io tx estimate mode s v root other display r d (.ok none),
    DriverEntryExisting.full,DriverEntryExisting.installed_eq,same]
  rfl

def Remaining (disk : Files) (kind : InputKind) : Prop :=
  (kind = .caller → Safe io tx disk) ∧
  ∀ h, before (atDisk io tx disk) disk = .ok h →
    match kind with
    | .caller => ∃ out, after tx s v r disk h = .ok out ∧ Shows PC.program out
    | .repeated => (after tx s v r disk h).toOption = none
    | .renamed => System.beyond MissingPair.inputs MissingPair.program = none →
        (after tx s v r disk h).toOption = none

/-- No direct-group, load or successful setup premise. Only a reached
continuation owes a result. In particular the old output is unrestricted. -/
theorem claim :
    SystemEquivalentIfFor inv Scope (u).link ↔
      ∀ disk kind, Reads disk kind → Remaining io tx s v r disk kind := by
  rw [DriverScopeDisk.obligations_iff]
  unfold DriverScopeDisk.Obligations
  refine forall_congr' fun disk => forall_congr' fun kind => forall_congr' fun read => ?_
  have link : (u).link disk DriverRouteEvidence.Witness.args =
      ((before (atDisk io tx disk) disk).bind (after tx s v r disk)).toOption :=
    congrArg Except.toOption (run io tx estimate mode s v root other display r read)
  have safe : Safe io tx disk ↔ ∃ h, before (atDisk io tx disk) disk = .ok h :=
    (DriverEntryExisting.before_iff _).symm
  unfold Remaining
  cases h : before (atDisk io tx disk) disk with
  | error e =>
    cases kind <;> simp [link,safe,h,Except.bind,Except.toOption]
  | ok handle =>
    cases kind with
    | caller =>
      cases ha : after tx s v r disk handle <;>
        simp [link,safe,h,Except.bind,ha,Except.toOption]
    | repeated | renamed => simp [link,safe,h,Except.bind]

theorem necessary (equivalent : SystemEquivalentIfFor inv Scope (u).link)
    (read : Reads d .caller) : Safe io tx d :=
  ((claim io tx estimate mode s v root other display r).mp equivalent d .caller read).1 rfl

#print axioms run
#print axioms claim
#print axioms necessary
end LinkReference.Equivalence.DriverExistingSetup
