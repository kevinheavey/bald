import DriverRefusalTablesRun

/-! Normal completion at the actual serial job of DriverRefusalJoined.
No assumed diagnostic result or global provider invariant. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalTables
open bald_undefined_diagnose DriverProductionRefusal DriverRefusalJoined
open DriverRefusalRows (Access Handoff)
open DriverRefusalWeak (ResultForPair)
open DriverReadJoin (Reader Contracts)
open DriverProductionRoot.Bald (Types)
open DriverGnuDomain.MissingPair (files)
open DriverRefusalReturns (Work Primitives)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {σ α ρ : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  {j : Job σ} {a : Access σ} {p : BaldStage.Program α} {r : Reader ρ α}

/-- Use the result of DriverRefusalWeak.gnuPair at the same projection as
DriverRefusalJoined.refused, for either setting of strip. -/
theorem refused [bald_input_parse.Quiet ρ] [bald_input_parse.QuietTables ρ]
    [bald_input_parse.QuietClasses ρ]
    (settings : LinkReference.Command.State → BaldStage.Settings)
    (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types i α)) (strip : Bool)
    (laws : Contracts r) {x : DriverProductionRoot.Program (Types i α)}
    (sel : LinkRoutes.Stage.inputs (front settings i r tail) files (args strip) = some x)
    {pick : BaldStage.Program α → Option (Job σ)} (found : pick (project i x) = some j)
    (handoff : Handoff r a (project i x) j) (pair : ResultForPair (project i x) j)
    (host : Std.Usize.max = 2^64 - 1)
    (size : Allocated (project i x)) (law : Adapter σ) (tests : Structural σ)
    (w : Work j) (primitives : Primitives j) (empty : j.args.require_defined.val = []) :
    let c := front settings i r tail
    let adapter := fromRoot (i := layers i α) pick
    let calls := connect (i := stages (layers i α) α) c adapter
    Local (project i x) a j ∧ ¬ Nonempty (Hit j) ∧
      (∃ e, run (i := stages (layers i α) α) c adapter x = .error (some e)) ∧
      calls.undefined x.settings x.files x.binding x.live = none ∧
      (driven (i := stages (layers i α) α) calls).link files (args strip) = none := by
  obtain ⟨us,objects,readable,parsed⟩ := DriverRefusalTables.read settings i laws tail strip
  have eq : (project i x).files = us := Option.some.inj ((LinkRoutes.known sel).2.1.symm.trans objects)
  rw [← eq] at parsed readable
  let t : InputsFor r (project i x) a j := ⟨readable,parsed,handoff,pair,size,law,tests⟩
  obtain ⟨_,_,run_⟩ := guardedReport t w primitives empty
  exact close settings i tail strip sel found readable handoff pair host ⟨_,_,_,run_⟩

#print axioms refused
end LinkReference.Equivalence.DriverRefusalTables
