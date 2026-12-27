import DriverDriveSitesRun
import DriverProductionObserveInput

/-! Project the actual two control executions onto the existing Native
interface. Neither previous caller field is read. No claim about
with_kind, complete_link, commit, rollback, or an actual filesystem
image follows from this observation of finish. -/
namespace LinkReference.Equivalence.DriverDriveSites
open DriverProductionObserve DriverProductionRoot
open DriverFreshExits (argv)
open CoreLink (Files)
open LinkRoutes (Types)

set_option maxRecDepth 8192
attribute [local irreducible] callFull callExpanded

variable {T : Types} {ε G P R D L : Type}

def observe (v : Option (Reg ε G P)) := v.bind result

theorem expandedTotal (l : Leaves ε G P) (g : G) :
    (observe (callExpanded l g)).isSome = true := by
  rw [expandedResult]; rfl

theorem fullTotal (l : Leaves ε G P) :
    (observe (callFull l)).isSome = true := by
  rw [fullResult]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  exact expandedTotal _ _

def linkExpanded (l : Leaves ε G P) (g : G) : Answer ε :=
  (observe (callExpanded l g)).get (expandedTotal l g)

def linkFull (l : Leaves ε G P) : Answer ε :=
  (observe (callFull l)).get (fullTotal l)

theorem expandedEq (l : Leaves ε G P) (g : G)
    (plain : ∀ p e, l.prepare g = .ok p → l.write p = .error e → l.quotes e = false) :
    linkExpanded l g = (l.prepare g).bind l.write := by
  apply Option.some.inj
  unfold linkExpanded
  rw [Option.some_get,expandedResult]
  cases h : l.prepare g with
  | error => rfl
  | ok p =>
    cases hw : l.write p with
    | ok => simp [observe,result,Except.bind,hw,tagged]
    | error e => simp [observe,result,Except.bind,hw,tagged,plain p e h hw]

theorem runEq (l : Leaves ε G P) (ready : l.setup = .ok ())
    (direct : ∀ g, l.inputs = .ok g → l.implicitArgs g = .ok () ∧ l.member g = .ok g) :
    linkFull l = l.inputs.bind (linkExpanded l) := by
  apply Option.some.inj
  unfold linkFull
  rw [Option.some_get,fullResult,ready]
  cases h : l.inputs with
  | error => rfl
  | ok g =>
    obtain ⟨a,b⟩ := direct g h
    simp only [a,b,Except.bind,linkExpanded,Option.some_get]

/-- Supplemental leaf observations for a fixed invocation. setup may fail
even when opening would succeed. No global assumption on finish errors. -/
structure Aux (ε G : Type) where
  setup : Files → List String → Except ε Unit
  implicitArgs : G → Except ε Unit
  member : G → Except ε G
  quotes : ε → Bool
  context : ε → ε

variable (r : Native T ε G P R D L) (s : Aux ε G) (fs : Files)

def leaves (files : Files) (args : List String) : Leaves ε G P :=
  ⟨s.setup files args,r.expand files args,s.implicitArgs,s.member,r.load,r.finish,s.quotes,s.context⟩

/-- The fixed fs/argv in expanded supply unused caller registers.
Only the run field can read setup and expand. -/
def project : Native T ε G P R D L :=
  { r with
    run := fun files args => linkFull (leaves r s files args)
    expanded := linkExpanded (leaves r s fs argv) }

theorem run (ready : s.setup fs argv = .ok ())
    (direct : ∀ g, r.expand fs argv = .ok g → s.implicitArgs g = .ok () ∧ s.member g = .ok g) :
    (project r s fs).run fs argv = (r.expand fs argv).bind (project r s fs).expanded :=
  runEq (leaves r s fs argv) ready direct

theorem expandedSite (g : G)
    (plain : ∀ p e, r.load g = .ok p → r.finish p = .error e → s.quotes e = false) :
    (project r s fs).expanded g = (r.load g).bind r.finish :=
  expandedEq (leaves r s fs argv) g plain

/-- The other owners supply workers and loaded. No success of load
is needed in expandedSite itself. -/
def intake (front : Front T) (x : T.Settings) (raw : G → Inputs T.Object)
    (ready : s.setup fs argv = .ok ())
    (direct : ∀ g, r.expand fs argv = .ok g → s.implicitArgs g = .ok () ∧ s.member g = .ok g)
    (plain : ∀ g p e, r.expand fs argv = .ok g → r.load g = .ok p →
      r.finish p = .error e → s.quotes e = false)
    (workers : (r.expand fs argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((groups front fs x).mapM id).map (x,·))
    (loaded : ∀ g, r.expand fs argv = .ok g →
      ∃ pop, r.load g = .ok pop ∧ r.objects pop = (raw g).map Raw.object) :
    Intake (project r s fs) front fs x :=
  ⟨raw, run r s fs ready direct, workers,
   fun g hg => expandedSite r s fs g fun p e => plain g p e hg, loaded⟩

#print axioms expandedTotal
#print axioms fullTotal
#print axioms run
#print axioms expandedSite
#print axioms intake
end LinkReference.Equivalence.DriverDriveSites
