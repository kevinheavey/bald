import DriverRefusalReturnsRun

/-! Normal completion at the actual serial job of DriverRefusalJoined.
No assumed diagnostic result or global provider invariant. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalReturns
open bald_undefined_diagnose DriverProductionRefusal DriverRefusalJoined
open DriverRefusalRows (Access Handoff)
open DriverRefusalWeak (ResultForPair)
open DriverReadJoin (Reader Contracts)
open DriverProductionRoot.Bald (Types)
open DriverGnuDomain.MissingPair (files)
open private policy from DriverPositiveDiag
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {σ α ρ : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  {j : Job σ} {a : Access σ} {p : BaldStage.Program α} {r : Reader ρ α}

/-- Even the error branch returns normally through Aeneas. The caller
keeps the original resolution and receives Rust Err. -/
theorem reported (seen : Seen r p.files) (handoff : Handoff r a p j) (pair : ResultForPair p j)
    (t : Tables j a) (w : Work j) (calls : Primitives j) (empty : j.args.require_defined.val = []) :
    ∃ e back, j.call = ok (.Err e,j.res,back) := by
  obtain ⟨h,⟨site,same⟩,_⟩ := localRow seen handoff pair
  obtain ⟨u,v,both,_⟩ := seen
  have two : j.args.files.val.length = 2 := by rw [handoff.same.files,both]; rfl
  obtain ⟨cs,es,chosen,diag,one⟩ := ordinary t w calls h same two
  obtain ⟨_,contains⟩ := policy j.args.unresolved
  have req := calls.required _ j.res j.diagnostics empty
  obtain ⟨text,formatted⟩ := calls.formatError es one
  obtain ⟨e,wrapped⟩ := calls.wrap text
  have nonempty : alloc.vec.Vec.is_empty es = ok false := by
    have ne : es.val ≠ [] := by intro eq; rw [eq] at one; contradiction
    simp [alloc.vec.Vec.is_empty,ne]
  unfold choose at chosen
  refine ⟨e,fun later => { j.res with file_globals := later.file_globals },?_⟩
  simp only [Job.call,diagnose_live_undefined,lift,bind_ok,contains,h.strict.gnu,h.strict.final,
    handoff.same.fixed,handoff.same.exe,Bool.false_eq_true,ite_false,chosen,req,diag,uncurry,
    nonempty,formatted,wrapped]

theorem returns (seen : Seen r p.files) (handoff : Handoff r a p j) (pair : ResultForPair p j)
    (t : Tables j a) (w : Work j) (calls : Primitives j) (empty : j.args.require_defined.val = []) :
    j.Returns := by
  obtain ⟨_,_,run⟩ := reported seen handoff pair t w calls empty
  exact ⟨_,_,_,run⟩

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
    (t : Tables j a) (w : Work j) (primitives : Primitives j) (empty : j.args.require_defined.val = []) :
    let c := front settings i r tail
    let adapter := fromRoot (i := layers i α) pick
    let calls := connect (i := stages (layers i α) α) c adapter
    Local (project i x) a j ∧ ¬ Nonempty (Hit j) ∧
      (∃ e, run (i := stages (layers i α) α) c adapter x = .error (some e)) ∧
      calls.undefined x.settings x.files x.binding x.live = none ∧
      (driven (i := stages (layers i α) α) calls).link files (args strip) = none := by
  have reached := selected settings i tail strip laws sel
  exact close settings i tail strip sel found reached handoff pair host
    (returns reached handoff pair t w primitives empty)

#print axioms reported
#print axioms returns
#print axioms refused
end LinkReference.Equivalence.DriverRefusalReturns
