import DriverMissingRequire
import DriverRefusalJobNative

/-! The argument and selection-policy extractions have distinct ElfArgs
types. Install the actual vector at the policy constructor and the GC bit
at the measured caller. Other fields and the DSO slice stay arbitrary.
Identification of this installation with the enclosing Rust caller, and
the other pre-diagnostic effects, remain separate obligations. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverMissingRequire
open bald_undefined_diagnose DriverResolutionState
open DriverDiagnoseJoin DriverProductionRefusal DriverRefusalJob DriverRefusalJoined
open DriverGnuDomain.MissingPair (files)
open DriverProductionObserve (Sites)
open DriverProductionRoot.Bald (Types)
open DriverRefusalRows (Access Handoff)
open DriverRefusalWeak (ResultForPair)
open DriverReadJoin (Reader Contracts)
open DriverRefusalReturns (Work Primitives)
open DriverRefusalTables (Allocated Adapter Structural)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ τ S : Type} [Foreign σ] [bald_args.Foreign τ]
  {d : CommandClaim.Driver τ} {out : bald_args.bald_args_finish.Finished (σ := τ)}

def applyOptions (result : bald_args.bald_args_finish.Finished (σ := τ)) (c : Caller σ) :
    Caller σ :=
  { c with enabled := result.elf.layout.gc_sections
           path.elf.dynamic.require_defined := result.elf.dynamic.require_defined }

/-- Exactly the remaining calls and fields of Before. None constrains
the required vector or the GC bit supplied by the adapter. -/
structure Effects (c : Caller σ) (bound aliased restored : Res σ) : Prop where
  static_ : c.shared = false
  fixed : c.pic = false
  final : c.relocatable = false
  gnu : c.lld = false
  script : c.script = none
  noCommon : bound.has_common = false
  bounds : c.path.finish.default_bounds bound = bound
  provides : c.path.finish.apply_common_provides bound = bound
  install : c.path.finish.install bound = bound
  aliasCall : c.path.sites.discarded_alias_values (arguments (c.job bound)) bound = some aliased
  aliases : Writes AliasWrite bound aliased
  common : c.path.allocate = true →
    c.path.sites.discard_common (arguments (c.job bound)) aliased = some aliased
  referenceCall : c.path.sites.check_script_discarded_references (arguments (c.job bound)) false
    (some none) aliased = some restored
  references : Writes RestoreWrite aliased restored
  dynamic : c.path.sites.bind (arguments (c.job bound)) restored = some restored
  lto : c.path.sites.check (arguments (c.job bound)) none restored = some ()

theorem before {c : Caller σ} {bound aliased restored : Res σ}
    (t : Translation d files ["a.o","b.o"] out S)
    (h : Effects (applyOptions out c) bound aliased restored) :
    Before (applyOptions out c) bound aliased restored := by
  obtain ⟨_,empty,off⟩ := translated DriverGnuDomain.MissingPair.member t
  exact ⟨⟨empty,h.gnu,h.script,h.noCommon,h.bounds,h.provides,h.install,h.aliasCall,h.aliases,
    h.common,h.referenceCall,h.references,h.dynamic,h.lto⟩,h.static_,h.fixed,h.final,off⟩

open bald_undefined_collect DriverDiagLive
open bald_args_diagnostics (ResolveError Diagnostics)
open DriverRefusalReturns (PrintCalls context position)

/-- The remaining foreign calls for reporting one PC32 use. The required
symbol check itself is installed from the same policy as the constructor. -/
structure Rendering [Calls σ] (j : Job σ) : Prop where
  cache : ∃ lc, bald_undefined_references.lines.LineCache.new (σ := σ) false = ok lc ∧
    ∀ (k : Nat) g, j.res.globals.val[k]? = some g → ¬ DriverPositiveDiag.Quiet g →
      PrintCalls (context j lc) position g
  find : ∀ bytes, ∃ answer, bald_byte_search.find (σ := σ) 64#u8 bytes = ok answer
  formatError : ∀ es : alloc.vec.Vec ResolveError, es.val.length = 1 →
    ∃ text, Diagnostics.undefined_errors j.diagnostics es false = ok text
  wrap : ∀ text : String, ∃ e, bald_error.resolution (σ := σ)
    (core.convert.IntoFrom (core.convert.FromSame String)) text = ok e

variable {α ρ ε G P R D L : Type} [SharedTypes.Foreign α]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  {reader : Reader ρ α} {i : BaldStage.Inner}

def settings (s : LinkReference.Command.State) : BaldStage.Settings :=
  let j := s.job
  { entry := j.options.start.bytes, forced := j.options.forced.map (·.bytes)
    defined := j.options.definitions.map fun x => (x.name.bytes,x.value)
    gc := j.gc, index := j.frameHeader, finish := j.finish, words := args true }

/-- Use the same stripped options for the front and the measured call.
The native implementation still has to agree on both diagnostic arms. -/
theorem renamed [bald_input_parse.Quiet ρ] [bald_input_parse.QuietTables ρ]
    [bald_input_parse.QuietClasses ρ]
    (r : Sites (layers i α).types ε G P R D L)
    (output : P → bald_args.bald_args_finish.Finished (σ := τ))
    (base : P → Caller σ) (resolution : R → Res σ)
    (tail : LinkRoutes.Calls (Types i α)) (laws : Contracts reader)
    {g : G} {pop : P} {b : R} {aliased restored : Res σ}
    (t : Translation d files ["a.o","b.o"] (output pop) S)
    (same : r.settings g = BaldStageCommand.settings t.options (args true))
    (opened : r.expand files (args true) = .ok g) (loaded : r.load g = .ok pop)
    (prepared : DriverProductionObserve.Prepared (front settings i reader tail) (r.settings g) (r.objects pop))
    (objects : LinkRoutes.Ideal.objects (front settings i reader tail) files (args true) =
      some (r.objects pop))
    (bound : r.bind pop = .ok b)
    (bind : (front settings i reader tail).bind (r.settings g) (r.objects pop)
      prepared.dropped prepared.winners = (r.bind pop).toOption.map r.binding)
    (live : r.kept b = (front settings i reader tail).kept prepared.dropped)
    {success : P → R → Res σ → D} {outside : P → R → Except anyhow.Error D}
    (effects : Effects (applyOptions (output pop) (base pop)) (resolution b) aliased restored) :
    let c := applyOptions (output pop) (base pop)
    letI : Calls σ := c.path.installed
    let x := invocation r g pop b
    let j := c.job restored
    let adapter := fromRoot (i := layers i α) (pick c (resolution b))
    ∀ {a : Access σ},
    DriverRefusalJob.Implements r (fun p => applyOptions (output p) (base p)) resolution success outside →
    Handoff reader a (project i x) j → ResultForPair (project i x) j →
    Allocated (project i x) → Adapter σ → Structural σ → Work j → Rendering j →
    names c.path = ok (Slice.new String) ∧
    c.measure c.enabled (resolution b) = some j ∧ adapter x = some j ∧
    ∃ e : ε, Report j (erase e) ∧
      run (i := stages (layers i α) α) (front settings i reader tail) adapter x = .error (some (erase e)) ∧
      r.bind pop = .ok b ∧ r.diagnose pop b = .error e := by
  intro c x j adapter a implementation handoff pair size law tests w render
  let _ : Calls σ := c.path.installed
  have primitives : Primitives (c.job restored) :=
    ⟨DriverQuietRequired.installed c.path.base c.path.policy,render.cache,render.find,
      render.formatError,render.wrap⟩
  have dom : DriverGnuDomain.Domain files (args true) := DriverGnuDomain.MissingPair.member
  have eq : r.settings g = settings (DriverStripParity.state true ["a.o","b.o"]) :=
    same.trans (translated dom t).1
  obtain ⟨us,_,cmd,_⟩ := DriverReadJoin.gnu settings reader laws i tail
    (strip := true) (paths := ["a.o","b.o"]) dom (DriverReadJoin.ready .renamed)
  rw [← eq] at cmd
  have prior := before t effects
  obtain ⟨_,_,early,_,_,measuredCall⟩ := measured prior
  obtain ⟨_,_,_,hit,error⟩ := DriverRefusalJob.native r
    (fun p => applyOptions (output p) (base p)) resolution settings tail true laws
    opened loaded prepared cmd objects bound bind live implementation prior handoff pair size law tests w primitives
  exact ⟨early,measuredCall,hit,error⟩

#print axioms before
#print axioms renamed
end LinkReference.Equivalence.DriverMissingRequire
