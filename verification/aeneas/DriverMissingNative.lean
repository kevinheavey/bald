import DriverMissingNativeCall
import DriverMissingNativeGates
import DriverMissingNativeExit

/-! From the selected GNU prefix to the expanded error exit. The
diagnostic adapter reads the selected program. The earlier call sites
must deliver that job's resolution for the actual population and bind
return. No successful layout, emission or link is required. -/
namespace LinkReference.Equivalence.DriverMissingNative
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRoot DriverProductionObserve DriverProductionRefusal
open DriverProductionRoot.Bald (Types)
open DriverReadJoin (Contracts Reader)
open DriverRefusalRows (Access Handoff)
open DriverRefusalWeak (ResultForPair)
open DriverRefusalReturns (Tables Work Primitives)
open DriverGnuDomain.MissingPair (files)
open DriverFreshExits (argv)
open DriverRefusalJoined (layers project)
open Control_bald_elf_finish_resolution (fn_run)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ α ρ ε G P R D L : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  [bald_input_parse.Quiet ρ] [bald_input_parse.QuietTables ρ] [bald_input_parse.QuietClasses ρ]
  {i : BaldStage.Inner} {reader : Reader ρ α}
  (settings : LinkReference.Command.State → BaldStage.Settings)
  (tail : LinkRoutes.Calls (Types i α))
  (s : DriverDriveSites.Aux ε G) (resolve : String → String) (display : ε → String)
  (r : Native (Types i α) ε G P R D L)

abbrev parser (i : BaldStage.Inner) (reader : Reader ρ α) :=
  Bald.front i (DriverReadJoin.source reader (DriverReadJoin.command settings))

abbrev adapter (i : BaldStage.Inner) (pick : BaldStage.Program α → Option (Job σ)) :
    Read (layers i α) σ := fromRoot (i := layers i α) pick

/-- Only the two pre-diagnostic forks and their local gate equations
are needed after loading. In particular no ReachedOutput is requested. -/
def PreparedAt (reader : Reader ρ α) (pick : BaldStage.Program α → Option (Job σ)) :=
  ∀ g pop, r.expand files argv = .ok g → r.load g = .ok pop →
    ∃ p : DriverProductionObserve.Prepared (calls (parser settings i reader)
      (installed (parser settings i reader) tail (adapter i pick))) (r.settings g) (r.objects pop),
      Gates r pop p

omit [bald_input_parse.Quiet ρ] [bald_input_parse.QuietTables ρ]
    [bald_input_parse.QuietClasses ρ] in
private theorem commandAt {x : DriverProductionRoot.Program (Types i α)}
    (sel : LinkRoutes.Stage.inputs (DriverRefusalJoined.front settings i reader tail) files argv =
      some x) :
    (parser settings i reader).command files argv = some (x.settings,paths) := by
  have cmd : (parser settings i reader).command files argv =
      some (settings (DriverStripParity.state true paths),paths) :=
    DriverReadJoin.interpreted settings (strip := true) (paths := paths) DriverGnuDomain.MissingPair.member
  obtain ⟨xs,atX⟩ := (LinkRoutes.known sel).1
  change (calls (parser settings i reader) tail).openInputs files argv = some (x.settings,xs) at atX
  rw [opened _ _ cmd] at atX
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp atX
  exact cmd.trans (congrArg (fun k => some (k,paths)) (congrArg Prod.fst eq))

/-- The token in the Rust result has type Unit in the extraction. The
payload e below comes from the native result itself. Keep that very
value through script_errors::locate and the projected caller. -/
theorem missing (laws : Contracts reader)
    {x : DriverProductionRoot.Program (Types i α)}
    (sel : LinkRoutes.Stage.inputs (DriverRefusalJoined.front settings i reader tail) files argv =
      some x)
    (raw : G → Inputs (BaldStage.Parsed α))
    (setup : s.setup files argv = .ok ())
    (direct : ∀ g, r.expand files argv = .ok g → s.implicitArgs g = .ok () ∧ s.member g = .ok g)
    (workers : (r.expand files argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((groups (parser settings i reader) files x.settings).mapM id).map (x.settings,·))
    (loaded : ∀ g, r.expand files argv = .ok g →
      ∃ pop, r.load g = .ok pop ∧ r.objects pop = (raw g).map Raw.object)
    {pick : BaldStage.Program α → Option (Job σ)} {j : Job σ} {access : Access σ}
    (prepared : PreparedAt settings tail r reader pick)
    (found : pick (project i x) = some j)
    (q : P → Path σ) (resolution : R → bald_undefined_diagnose.bald_resolve_types.Resolution (σ := σ))
    (before : ∀ g pop a, r.expand files argv = .ok g → r.load g = .ok pop →
      r.bind pop = .ok a → atCall (q pop) j (resolution a) = some j.res)
    (handoff : Handoff reader access (project i x) j)
    (pair : ResultForPair (project i x) j)
    (tables : Tables j access) (work : Work j) (primitives : Primitives j)
    (empty : j.args.require_defined.val = []) :
    let native := caller s resolve display r
    let c := installed (parser settings i reader) tail (adapter i pick)
    ∃ g pop a e token back, ∃
        (p : DriverProductionObserve.Prepared (calls (parser settings i reader) c)
          (r.settings g) (r.objects pop)),
      Entry native files argv g pop ∧ r.settings g = x.settings ∧ r.objects pop = x.files ∧
      r.bind pop = .ok a ∧ r.binding a = x.binding ∧ r.kept a = x.live ∧
      Gates r pop p ∧
      c.bind (r.settings g) (r.objects pop) p.dropped p.winners = some x.binding ∧
      c.undefined (r.settings g) (r.objects pop) x.binding (c.kept p.dropped) = none ∧
      j.call = ok (.Err token,j.res,back) ∧
      invoke (q pop) j (resolution a) = some (ok (.Err token,j.res,back)) ∧
      r.diagnose pop a = .error e ∧ r.finish pop = .error e ∧
      native.expanded g = .error e ∧ native.run files argv = .error e ∧
      ∀ w, Control.Returns fn_run errorView w → w.foldl (transfer e) none = some (.returned,e) := by
  have intake := DriverDriveRefusal.intake s files resolve display r
    (DriverDriveRefusal.ordinary (DriverUnifiedScope.inhabited .renamed))
    (parser settings i reader) x.settings raw setup direct workers loaded
  have seen := DriverRefusalJoined.selected settings i tail true laws sel
  obtain ⟨g,pop,entry,setting,objectsEq⟩ :=
    enter (tail := tail) sel intake (commandAt settings tail sel)
  obtain ⟨p,gates⟩ := prepared g pop entry.opened entry.loaded
  have atNative : LinkRoutes.Stage.inputs (DriverRefusalJoined.front settings i reader tail)
      files argv = some ⟨r.settings g,r.objects pop,x.binding,x.live⟩ := by
    change r.settings g = x.settings at setting
    change r.objects pop = x.files at objectsEq
    rw [setting,objectsEq]
    exact sel
  obtain ⟨a,bound,same,_,kept⟩ := binding atNative gates
  have chosen : adapter i pick ⟨r.settings g,r.objects pop,r.binding a,r.kept a⟩ = some j := by
    change r.settings g = x.settings at setting
    change r.objects pop = x.files at objectsEq
    rw [setting,objectsEq,same,kept]
    exact found
  obtain ⟨token,back,actual,ran⟩ := diagnostic (before g pop a entry.opened entry.loaded bound)
    seen handoff pair tables work primitives empty
  obtain ⟨bindSite,undefinedSite,e,bad⟩ := sites gates bound chosen actual
  rw [same] at bindSite undefinedSite
  exact ⟨g,pop,a,e,token,back,p,entry,setting,objectsEq,bound,same,kept,gates,
    bindSite,undefinedSite,actual,ran,bad,
    propagate s resolve display r entry gates bound bad⟩

#print axioms missing
end LinkReference.Equivalence.DriverMissingNative
