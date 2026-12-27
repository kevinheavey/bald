import DriverRefusalJobRead

/-! The error from the measured call, before the stage drops its payload.
Keep the singleton error vector and actual formatter result as the
extraction represents anyhow::Error by Unit. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalJob
open bald_undefined_diagnose DriverProductionRefusal DriverRefusalJoined
open DriverRefusalTables (InputsFor Allocated Adapter Structural)
open DriverRefusalReturns (Work Primitives choose)
open DriverRefusalRows (Access Handoff)
open DriverRefusalWeak (ResultForPair)
open DriverReadJoin (Reader Contracts)
open DriverProductionRoot.Bald (Types)
open DriverGnuDomain.MissingPair (files)
open bald_args_diagnostics (ResolveError Diagnostics)
open private policy from DriverPositiveDiag
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ α ρ : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  {a : Access σ} {p : BaldStage.Program α} {r : Reader ρ α}
  {c : Caller σ} {bound aliased restored : Res σ}

/-- Every observation uses the same returned error and the same resolution. -/
def Report (j : Job σ) (e : anyhow.Error) : Prop :=
  (∃ cs es text, choose j = ok cs ∧
    diagnose_undefined .alone j.diagnostics cs j.res.globals.deref
      j.res.file_globals.deref j.args j.res.strong_dynamic_references
      (alloc.vec.Vec.new ResolveError) = ok (j.res.strong_dynamic_references,es) ∧
    es.val.length = 1 ∧ Diagnostics.undefined_errors j.diagnostics es false = ok text ∧
    bald_error.resolution (σ := σ) (core.convert.IntoFrom (core.convert.FromSame String)) text = ok e) ∧
  j.call = ok (.Err e,j.res,fun later => { j.res with file_globals := later.file_globals })

theorem report {j : Job σ} (t : InputsFor r p a j) (w : Work j)
    (calls : Primitives j) (empty : j.args.require_defined.val = []) :
    ∃ e, Report j e := by
  obtain ⟨h,⟨site,same⟩,_⟩ := localRow t.reached t.handoff t.pair
  obtain ⟨u,v,both,_⟩ := t.reached
  have two : j.args.files.val.length = 2 := by rw [t.handoff.same.files,both]; rfl
  obtain ⟨cs,es,chosen,diag,one⟩ := DriverRefusalTables.serial t w calls h same two
  obtain ⟨text,formatted⟩ := calls.formatError es one
  obtain ⟨e,wrapped⟩ := calls.wrap text
  refine ⟨e,⟨cs,es,text,chosen,diag,one,formatted,wrapped⟩,?_⟩
  obtain ⟨_,contains⟩ := policy j.args.unresolved
  have req := calls.required _ j.res j.diagnostics empty
  have nonempty : alloc.vec.Vec.is_empty es = ok false := by
    have ne : es.val ≠ [] := by intro eq; rw [eq] at one; contradiction
    simp [alloc.vec.Vec.is_empty,ne]
  unfold choose at chosen
  simp only [Job.call,diagnose_live_undefined,lift,bind_ok,contains,h.strict.gnu,h.strict.final,
    t.handoff.same.fixed,t.handoff.same.exe,Bool.false_eq_true,ite_false,chosen,req,diag,uncurry,
    nonempty,formatted,wrapped]

/-- Inputs and diagnostics for one selected invocation. No job selector,
precomputed early slice, normal diagnosis premise or chosen error. -/
theorem refused [bald_input_parse.Quiet ρ] [bald_input_parse.QuietTables ρ]
    [bald_input_parse.QuietClasses ρ]
    (settings : LinkReference.Command.State → BaldStage.Settings)
    (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types i α)) (strip : Bool)
    (laws : Contracts r) {x : DriverProductionRoot.Program (Types i α)}
    (sel : LinkRoutes.Stage.inputs (front settings i r tail) files (args strip) = some x)
    (prior : Before c bound aliased restored)
    (handoff : Handoff r a (project i x) (c.job restored))
    (pair : ResultForPair (project i x) (c.job restored))
    (size : Allocated (project i x)) (law : Adapter σ) (tests : Structural σ)
    (w : Work (c.job restored)) (primitives : Primitives (c.job restored)) :
    let j := c.job restored
    let prefixCalls := front settings i r tail
    let adapter := fromRoot (i := layers i α) (pick c bound)
    let calls := connect (i := stages (layers i α) α) prefixCalls adapter
    Operands ∧ c.measure c.enabled bound = some j ∧ adapter x = some j ∧
    Local (project i x) a j ∧ ¬ Nonempty (Hit j) ∧
    (∃ e, Report j e ∧ observe (c.measure c.enabled bound) = .returned (.error e) ∧
      run (i := stages (layers i α) α) prefixCalls adapter x = .error (some e)) ∧
    calls.undefined x.settings x.files x.binding x.live = none ∧
    (driven (i := stages (layers i α) α) calls).link files (args strip) = none := by
  obtain ⟨us,objects,readable,parsed⟩ := DriverRefusalTables.read settings i laws tail strip
  have eq : (project i x).files = us := Option.some.inj ((LinkRoutes.known sel).2.1.symm.trans objects)
  rw [← eq] at parsed readable
  let t : InputsFor r (project i x) a (c.job restored) :=
    ⟨readable,parsed,handoff,pair,size,law,tests⟩
  obtain ⟨e,err⟩ := report t w primitives rfl
  have atCall := (measured prior).2.2.2.2.2
  let adapter := fromRoot (i := layers i α) (pick c bound)
  have atRoot : adapter x = some (c.job restored) := found prior handoff.same
  have returned := (error_iff (c.job restored) e).mpr ⟨_,_,err.2⟩
  have bad : run (i := stages (layers i α) α) (front settings i r tail) adapter x =
      .error (some e) := (payload_iff _ _ _).mpr (by rw [atRoot]; exact returned)
  exact ⟨operands,atCall,atRoot,localRow readable handoff pair,pair.noHit,
    ⟨e,err,by rw [atCall]; exact returned,bad⟩,
    DriverProductionMissing.reachedError
      (run := run (i := stages (layers i α) α) (front settings i r tail) adapter) sel ⟨some e,bad⟩⟩

#print axioms report
#print axioms refused
end LinkReference.Equivalence.DriverRefusalJob
