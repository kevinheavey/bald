import DriverDriveImplicit
import DriverDriveMember
import DriverDriveRefusalScope
import DriverProductionObserveScope

/-! Join the three projections at the non-relocatable full-link caller.
The implicit view supplies the actual raw rows for workers, implied
inputs and load. The configuration fields remain observations of the
expansion owner. The setup and handle continuations remain external. -/
namespace LinkReference.Equivalence.DriverIntakeJoin
open DriverProductionRoot DriverProductionObserve DriverDriveSites
open DriverDriveMember (Workers ReadPair Leading)
open DriverFreshExits (argv)
open CoreLink (Files)

set_option maxRecDepth 8192
attribute [local irreducible] callFull callExpanded DriverDriveImplicit.original DriverDriveMember.call

variable {τ : Type} [bald_output_apply_types.Foreign τ]
  {ε G P R D L C E H X : Type}

abbrev View (τ : Type) [bald_output_apply_types.Foreign τ] (C E H X : Type) :=
  DriverDriveImplicit.Entry C E (Raw (BaldStage.Parsed τ)) H X

variable (s : Aux ε G) (view : G → View τ C E H X) (fs : Files)
  (resolve : String → String) (display : ε → String)

def raw (g : G) : Inputs (BaldStage.Parsed τ) := (view g).units

def aux : Aux ε G :=
  DriverDriveRefusal.install
    (DriverDriveImplicit.install (DriverDriveMember.project s (raw view)) view)
    fs resolve display

/-- Even the unrecognized-path fallbacks commute. -/
theorem commute :
    aux s view fs resolve display =
      DriverDriveMember.project
        (DriverDriveImplicit.install (DriverDriveRefusal.install s fs resolve display) view)
        (raw view) := rfl

theorem setup : (aux s view fs resolve display).setup = s.setup := rfl

variable {fs} {i : BaldStage.Inner} {src : Bald.Source τ} {x : BaldStage.Settings}
  {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  {state : DriverFreshExits.State}
  (r : Native (Bald.Types i τ) ε G P R D L)

/-- No premise on the return of either call. In particular, the
implicit return includes the *same* units examined by append_member. -/
theorem sameBatch (layouts : bald_input_parse.Layouts σ)
    (fresh : DriverFreshExits.Fresh fs state) (reads : ReadPair i src fs x)
    (lead : Leading σ src fs x) (workers : Workers r src fs x (raw view))
    (flags : ∀ g, r.expand fs argv = .ok g → DriverDriveImplicit.Fresh (view g)) :
    ∃ g, r.expand fs argv = .ok g ∧ (raw view g).length = 2 ∧
      DriverDriveImplicit.original (view g) =
        some (view g, ((view g).common,(view g).elf),raw view g,(view g).cachePath) ∧
      DriverDriveMember.call (ε := ε) (raw view) g = some (.ok (),g) ∧
      (aux s view fs resolve display).implicitArgs g = .ok () ∧
      (aux s view fs resolve display).member g = .ok g := by
  obtain ⟨g,_,_,_,_,start,_,_,len,_,call,same,_⟩ :=
    DriverDriveMember.reached layouts fresh reads lead s (raw view) workers
  exact ⟨g,start,len,DriverDriveImplicit.originalArgs _ (flags g start),call,
    DriverDriveImplicit.implicitArgs (DriverDriveMember.project s (raw view)) view g
      (flags g start),same⟩

variable (layouts : bald_input_parse.Layouts σ)
  (scope : DriverUnifiedScope.Scope fs argv) (miss : state.cache.bind fs.read = none)
  (reads : ReadPair i src fs x) (lead : Leading σ src fs x)
  (workers : Workers r src fs x (raw view))
  (flags : ∀ g, r.expand fs argv = .ok g → DriverDriveImplicit.Fresh (view g))

include layouts scope miss reads lead workers flags in
theorem direct (g : G) (expanded : r.expand fs argv = .ok g) :
    (aux s view fs resolve display).implicitArgs g = .ok () ∧
    (aux s view fs resolve display).member g = .ok g := by
  obtain ⟨u,h,_,_,_,both⟩ := sameBatch s view resolve display r layouts
    (DriverProductionObserve.fresh scope state miss).1 reads lead workers flags
  cases h.symm.trans expanded
  exact both

/-- DriverDriveSites.intake with the stronger expanded-site proof
from Refusal, since the plain-error premise need not hold. -/
def intake (layouts : bald_input_parse.Layouts σ)
    (scope : DriverUnifiedScope.Scope fs argv) (miss : state.cache.bind fs.read = none)
    (reads : ReadPair i src fs x) (lead : Leading σ src fs x)
    (workers : Workers r src fs x (raw view))
    (flags : ∀ g, r.expand fs argv = .ok g → DriverDriveImplicit.Fresh (view g))
    (ready : s.setup fs argv = .ok ())
    (loaded : ∀ g, r.expand fs argv = .ok g →
      ∃ pop, r.load g = .ok pop ∧ r.objects pop = (raw view g).map Raw.object) :
    Intake (project r (aux s view fs resolve display) fs) (Bald.front i src) fs x :=
  DriverDriveRefusal.intake
    (DriverDriveImplicit.install (DriverDriveMember.project s (raw view)) view)
    fs resolve display r (DriverDriveRefusal.ordinary scope) (Bald.front i src) x
    (raw view) ready (direct s view resolve display r layouts scope miss reads lead workers flags)
    workers loaded

#print axioms commute
#print axioms setup
#print axioms sameBatch
#print axioms direct
#print axioms intake
end LinkReference.Equivalence.DriverIntakeJoin
