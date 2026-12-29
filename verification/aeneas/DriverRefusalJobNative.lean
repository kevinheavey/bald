import DriverRefusalJob
import DriverProductionObserveCalls

/-! Retain a single population and native bind witness. The continuation
after the diagnostic is outside this interface. In particular no equation
for the enclosing finish or the outer error exit is needed. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalJob
open DriverProductionObserve (Sites)
open DriverProductionRefusal DriverRefusalJoined bald_undefined_diagnose
open DriverProductionRoot.Bald (Types)
open DriverRefusalRows (Access Handoff)
open DriverRefusalWeak (ResultForPair)
open DriverReadJoin (Reader Contracts)
open DriverGnuDomain.MissingPair (files)
open DriverRefusalReturns (Work Primitives)
open DriverRefusalTables (Allocated Adapter Structural)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ α ρ G P R D L : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]

/-- Project the returned Rust result on the actual operands. Leave
unsupported calls and the successful continuation to the driver. -/
def diagnose (site : P → Caller σ) (resolution : R → Res σ)
    (success : P → R → Res σ → D) (outside : P → R → Except anyhow.Error D)
    (pop : P) (b : R) : Except anyhow.Error D :=
  let c := site pop
  match c.measure c.enabled (resolution b) with
  | none => outside pop b
  | some j =>
    match j.call.match with
    | .ok (.Err e,_,_) => .error e
    | .ok (.Ok (),after,_) => .ok (success pop b after)
    | _ => outside pop b

variable {i : BaldStage.Inner} {ε : Type}
  (r : Sites (layers i α).types ε G P R D L)
  (site : P → Caller σ) (resolution : R → Res σ)

/-- This local implementation can also be installed by a record update.
It leaves the settings, objects, binder and every other site untouched. -/
def install (base : Sites (layers i α).types anyhow.Error G P R D L)
    (success : P → R → Res σ → D) : Sites (layers i α).types anyhow.Error G P R D L :=
  { base with diagnose := diagnose site resolution success base.diagnose }

/-- Aeneas erases anyhow's contents. Never manufacture a native error
from Unit. Read the original error from the native return instead. -/
def erase (_ : ε) : anyhow.Error := ()

def Implements (success : P → R → Res σ → D) (outside : P → R → Except anyhow.Error D) : Prop :=
  ∀ pop b, (r.diagnose pop b).mapError erase = diagnose site resolution success outside pop b

theorem installed (base : Sites (layers i α).types anyhow.Error G P R D L)
    (success : P → R → Res σ → D) :
    Implements (install site resolution base success) site resolution success base.diagnose := by
  intro pop b
  change (diagnose site resolution success base.diagnose pop b).mapError erase = _
  cases diagnose site resolution success base.diagnose pop b <;> rfl

theorem sameError {pop : P} {b : R} {aliased restored : Res σ} {e}
    (prior : Before (site pop) (resolution b) aliased restored)
    (err : Report ((site pop).job restored) e)
    (success : P → R → Res σ → D) (outside : P → R → Except anyhow.Error D) :
    diagnose site resolution success outside pop b = .error e := by
  simp only [diagnose,(measured prior).2.2.2.2.2,err.2]
  rfl

def invocation (g : G) (pop : P) (b : R) : DriverProductionRoot.Program (Types i α) :=
  ⟨r.settings g,r.objects pop,r.binding b,r.kept b⟩

/-- Only the pre-diagnosis parts of the native gates. In particular,
there is no assumption about the result of the stage undefined guard. -/
theorem selected {g : G} {pop : P} {b : R} {strip : Bool}
    {c : LinkRoutes.Calls (layers i α).types}
    (prepared : DriverProductionObserve.Prepared c (r.settings g) (r.objects pop))
    {xs} (command : LinkRoutes.Ideal.command c files (args strip) = some (r.settings g,xs))
    (objects : LinkRoutes.Ideal.objects c files (args strip) = some (r.objects pop))
    (bound : r.bind pop = .ok b)
    (bind : c.bind (r.settings g) (r.objects pop) prepared.dropped prepared.winners =
      (r.bind pop).toOption.map r.binding)
    (live : r.kept b = c.kept prepared.dropped) :
    LinkRoutes.Stage.inputs c files (args strip) = some (invocation r g pop b) := by
  rw [bound] at bind
  have binding : LinkRoutes.Ideal.binding c files (args strip) = some (r.binding b) := by
    simp only [LinkRoutes.Ideal.binding,LinkRoutes.Ideal.winners,LinkRoutes.Ideal.dropped,
      LinkRoutes.Ideal.shards,command,objects,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,prepared.globals,prepared.comdat]
    exact bind
  apply LinkRoutes.program command objects binding
  simp [LinkRoutes.Ideal.live,LinkRoutes.Ideal.dropped,command,objects,prepared.comdat,
    binding,prepared.off,live]

variable {reader : Reader ρ α} {a : Access σ}

/-- At a Sites implementation of the measured diagnostic, expose the
exact native error together with the root error. The function equation
covers both returned arms and is proved above for install. -/
theorem native [bald_input_parse.Quiet ρ] [bald_input_parse.QuietTables ρ]
    [bald_input_parse.QuietClasses ρ]
    (settings : LinkReference.Command.State → BaldStage.Settings)
    (tail : LinkRoutes.Calls (Types i α)) (strip : Bool)
    (laws : Contracts reader)
    {g : G} {pop : P} {b : R} {aliased restored : Res σ}
    (opened : r.expand files (args strip) = .ok g) (loaded : r.load g = .ok pop)
    (prepared : DriverProductionObserve.Prepared (front settings i reader tail) (r.settings g) (r.objects pop))
    {xs} (command : LinkRoutes.Ideal.command (front settings i reader tail) files (args strip) =
      some (r.settings g,xs))
    (objects : LinkRoutes.Ideal.objects (front settings i reader tail) files (args strip) =
      some (r.objects pop))
    (bound : r.bind pop = .ok b)
    (bind : (front settings i reader tail).bind (r.settings g) (r.objects pop)
      prepared.dropped prepared.winners = (r.bind pop).toOption.map r.binding)
    (live : r.kept b = (front settings i reader tail).kept prepared.dropped)
    {success : P → R → Res σ → D} {outside : P → R → Except anyhow.Error D}
    (implementation : Implements r site resolution success outside)
    (prior : Before (site pop) (resolution b) aliased restored)
    (handoff : Handoff reader a (project i (invocation r g pop b)) ((site pop).job restored))
    (pair : ResultForPair (project i (invocation r g pop b)) ((site pop).job restored))
    (size : Allocated (project i (invocation r g pop b))) (law : Adapter σ) (tests : Structural σ)
    (w : Work ((site pop).job restored)) (primitives : Primitives ((site pop).job restored)) :
    let x := invocation r g pop b
    let c := front settings i reader tail
    let adapter := fromRoot (i := layers i α) (pick (site pop) (resolution b))
    LinkRoutes.Stage.inputs c files (args strip) = some x ∧
    r.expand files (args strip) = .ok g ∧ r.load g = .ok pop ∧
    adapter x = some ((site pop).job restored) ∧
    ∃ e : ε, Report ((site pop).job restored) (erase e) ∧
      run (i := stages (layers i α) α) c adapter x = .error (some (erase e)) ∧
      r.bind pop = .ok b ∧ r.diagnose pop b = .error e := by
  have sel := selected r prepared command objects bound bind live
  obtain ⟨_,_,hit,_,_,⟨e,err,_,bad⟩,_⟩ :=
    refused settings i tail strip laws sel prior handoff pair size law tests w primitives
  have projected := (implementation pop b).trans (sameError site resolution prior err success outside)
  refine ⟨sel,opened,loaded,hit,?_⟩
  cases nativeResult : r.diagnose pop b with
  | ok _ => rw [nativeResult] at projected; contradiction
  | error actual =>
    rw [nativeResult] at projected
    have eq : erase actual = e := Except.error.inj projected
    exact ⟨actual,eq.symm ▸ err,by rw [eq]; exact bad,bound,rfl⟩

#print axioms installed
#print axioms sameError
#print axioms selected
#print axioms native
end LinkReference.Equivalence.DriverRefusalJob
