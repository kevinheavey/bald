import DriverDriveRefusalText
import DriverDriveSites

/-! Discharge the error mapping in DriverDriveSites without requiring
quotes = false. The callback observes the actual filtered discriminant.
On Some it runs the checked search with the same error and snapshot.
The previous context leaf is used only outside the supported paths. -/
namespace LinkReference.Equivalence.DriverDriveRefusal
open DriverProductionObserve DriverProductionRoot DriverDriveSites
open DriverFreshExits (argv)
open CoreLink (Files)
open LinkRoutes (Types)

set_option maxRecDepth 8192
attribute [local irreducible] callExpanded callFull

variable {T : Types} {ε G P R D L : Type}
variable (s : Aux ε G) (fs : Files) (resolve : String → String) (display : ε → String)

/-- The ordinary command's two path operands and no auxiliary files.
display observes format!("{error:#}"). Its value is unconstrained. -/
def install : Aux ε G :=
  { s with
    quotes := fun e => (symbol (display e)).isSome
    context := fun e =>
      (locate fs resolve paths (display e) e).getD (s.context e) }

theorem contextEq (h : Binary fs) (e : ε) :
    (install s fs resolve display).context e = e := by
  simp [install,unchanged fs h]

variable (r : Native T ε G P R D L)

private theorem preserved (l : Leaves ε G P) (g : G) (frame : ∀ e, l.context e = e) :
    linkExpanded l g = (l.prepare g).bind l.write := by
  apply Option.some.inj
  unfold linkExpanded
  rw [Option.some_get,expandedResult]
  cases hp : l.prepare g with
  | error => rfl
  | ok p =>
    cases hw : l.write p <;> simp [observe,result,Except.bind,hw,tagged,frame]

theorem expandedSite (h : Binary fs) (g : G) :
    (project r (install s fs resolve display) fs).expanded g = (r.load g).bind r.finish :=
  preserved (leaves r (install s fs resolve display) fs argv) g (contextEq s fs resolve display h)

/-- Also usable with DriverDriveImplicit.install as s. No plain,
finish-success or preserved-error premise. -/
def intake (h : Binary fs) (front : Front T) (x : T.Settings) (raw : G → Inputs T.Object)
    (ready : s.setup fs argv = .ok ())
    (direct : ∀ g, r.expand fs argv = .ok g → s.implicitArgs g = .ok () ∧ s.member g = .ok g)
    (workers : (r.expand fs argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((groups front fs x).mapM id).map (x,·))
    (loaded : ∀ g, r.expand fs argv = .ok g →
      ∃ pop, r.load g = .ok pop ∧ r.objects pop = (raw g).map Raw.object) :
    Intake (project r (install s fs resolve display) fs) front fs x :=
  ⟨raw, DriverDriveSites.run r (install s fs resolve display) fs ready direct, workers,
    fun g _ => expandedSite s fs resolve display r h g, loaded⟩

#print axioms contextEq
#print axioms expandedSite
#print axioms LinkReference.Equivalence.DriverDriveRefusal.intake
end LinkReference.Equivalence.DriverDriveRefusal
