import DriverDriveImplicitRun
import DriverDriveSites

/-! Specialize DriverDriveSites.intake for the literal DriverFreshExits.argv.
The expansion owner supplies the three structural facts about the reached
batch, including the two fields of its original ELF configuration. No
argument outcome or post-state fact is required from that owner. -/
namespace LinkReference.Equivalence.DriverDriveImplicit
open DriverProductionObserve DriverProductionRoot
open DriverFreshExits (argv)
open CoreLink (Files)
open LinkRoutes (Types)

variable {T : Types} {ε G P R D L C E U H X : Type}
variable (s : DriverDriveSites.Aux ε G) (entry : G → Entry C E U H X)

/-- Preserve the old leaf outside the partial interpreter's domain.
On the checked path, unit erases the original view and unmodified batch
as in DriverDriveSites.Reg.batch. -/
def install : DriverDriveSites.Aux ε G :=
  { s with implicitArgs := fun g =>
      match original (entry g) with
      | some _ => .ok ()
      | none => s.implicitArgs g }

theorem implicitArgs (g : G) (fresh : Fresh (entry g)) :
    (install s entry).implicitArgs g = .ok () := by
  unfold install
  simp only [originalArgs (entry g) fresh]

variable (r : Native T ε G P R D L) (fs : Files)

theorem direct
    (fresh : ∀ g, r.expand fs argv = .ok g → Fresh (entry g))
    (member : ∀ g, r.expand fs argv = .ok g → s.member g = .ok g) :
    ∀ g, r.expand fs argv = .ok g →
      (install s entry).implicitArgs g = .ok () ∧ (install s entry).member g = .ok g :=
  fun g hg => ⟨implicitArgs s entry g (fresh g hg), member g hg⟩

def intake (front : Front T) (x : T.Settings) (raw : G → Inputs T.Object)
    (ready : s.setup fs argv = .ok ())
    (fresh : ∀ g, r.expand fs argv = .ok g → Fresh (entry g))
    (member : ∀ g, r.expand fs argv = .ok g → s.member g = .ok g)
    (plain : ∀ g p e, r.expand fs argv = .ok g → r.load g = .ok p →
      r.finish p = .error e → s.quotes e = false)
    (workers : (r.expand fs argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((groups front fs x).mapM id).map (x,·))
    (loaded : ∀ g, r.expand fs argv = .ok g →
      ∃ pop, r.load g = .ok pop ∧ r.objects pop = (raw g).map Raw.object) :
    Intake (DriverDriveSites.project r (install s entry) fs) front fs x :=
  DriverDriveSites.intake r (install s entry) fs front x raw ready
    (direct s entry r fs fresh member) plain workers loaded

#print axioms implicitArgs
#print axioms direct
#print axioms intake
end LinkReference.Equivalence.DriverDriveImplicit
