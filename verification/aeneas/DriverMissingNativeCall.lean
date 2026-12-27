import DriverResolutionState
import DriverRefusalReturns

/-! The resolution handed to the serial diagnostic may differ from the
one produced by the binder. Follow the ordinary GNU call sites before
using the local missing-pair proof on the returned state. -/
namespace LinkReference.Equivalence.DriverMissingNative
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverResolutionState DriverProductionRefusal DriverRefusalJoined
open DriverRefusalReturns (Tables Work Primitives)
open DriverRefusalRows (Access Handoff)
open DriverRefusalWeak (ResultForPair)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Path (σ : Type) [Foreign σ] where
  allocate : Bool
  print : Bool
  finish : BinderCalls σ
  sites : ProjectedCalls σ

variable {σ : Type} [Foreign σ]
  (q : Path σ) (j : Job σ) (initial : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := σ))

/-- The fromBinder result in DriverRefusalJob.measured is precisely
this pre-call interface. No job constructor is needed here. -/
def atCall := fromBinder q.allocate q.print q.finish q.sites j.args initial

variable [Calls σ]

/-- Keep the outer result and the borrow writeback. In particular an
earlier stop, a failed effect and a Rust Err are different observations. -/
def invoke := (atCall q j initial).map fun res =>
  diagnose_live_undefined .alone j.diagnostics res j.args

variable {q j initial}
theorem diagnostic {α ρ : Type} [SharedTypes.Foreign α]
    [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
    {reader : DriverReadJoin.Reader ρ α} {p : BaldStage.Program α} {access : Access σ}
    (before : atCall q j initial = some j.res) (seen : Seen reader p.files)
    (handoff : Handoff reader access p j) (pair : ResultForPair p j)
    (tables : Tables j access) (work : Work j) (primitives : Primitives j)
    (empty : j.args.require_defined.val = []) :
    ∃ e back, j.call = ok (.Err e,j.res,back) ∧
      invoke q j initial = some (ok (.Err e,j.res,back)) := by
  obtain ⟨e,back,ran⟩ := DriverRefusalReturns.reported seen handoff pair tables work primitives empty
  refine ⟨e,back,ran,?_⟩
  unfold invoke
  rw [before]
  exact congrArg some ran

#print axioms diagnostic
end LinkReference.Equivalence.DriverMissingNative
