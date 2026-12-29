import DriverIntakeBothSetup
import DriverIntakeBothLoad

/-! The same Native.run, setup, worker, implied-input and load sites
at either argv. Only the expanded continuation ignores the incoming
words. The full execution below uses the actual leaves throughout. -/
namespace LinkReference.Equivalence.DriverIntakeBoth
open Aeneas Aeneas.Std
open DriverProductionRoot DriverProductionObserve DriverDriveSites
open DriverColdIntake (Operands Sites live view Transfer)
open DriverPositiveExample

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] callFull callExpanded DriverDriveImplicit.original
  DriverDriveMember.call prepare installAt

variable {τ G X H ε R D L Stage : Type} [bald_input_materialize.Foreign τ]
  {i : BaldStage.Inner} {src : Bald.Source τ}
  {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  (o : Operands τ G X H) (r : Sites i τ ε G R D L) (b : Bool)
  (io : IOArgs ε H X Stage) (s : Aux ε G) (resolve : String → String) (display : ε → String)

def setup := installAt io o.frame.output_transaction o.estimate s b

def aux := DriverIntakeJoin.aux (setup o b io s) (view o r (stripDebug (settings b)))
  PC.files resolve display

variable [bald_input_materialize.Calls τ] (unsupported : ε)

noncomputable def caller :=
  project (live o r unsupported) (aux o r b io s resolve display) PC.files

local notation "a₀" => aux o r b io s resolve display
local notation "j" => caller o r b io s resolve display unsupported
local notation "l" => live o r unsupported
local notation "v" => view o r (stripDebug (settings b))
local notation "sites" => leaves l a₀ PC.files (words b)

theorem preserve : caller o r true io s resolve display unsupported =
    DriverColdIntake.caller o r false io.toOutput s resolve display unsupported := by
  unfold caller aux setup
  rw [unchanged,(flags true).2.2.1]
  rfl

/-- Local continuation after a successful expansion. In particular
even a quoted finish error returns through the actual context call. -/
theorem handoff (g : G) (hit : r.expand PC.files (words b) = .ok g)
    (scripts : o.scripts g = [])
    (member : DriverDriveMember.call (ε := ε) o.units g = some (.ok (),g))
    (p : DriverEagerPopulation.Prepared (BaldStage.Parsed τ)) (load : (l).load g = .ok p) :
    Entry j PC.files (words b) g p ∧ callFull sites = some (.returned (r.finish p)) ∧
    (j).run PC.files (words b) = r.finish p := by
  let base := setup o b io s
  let withMember := DriverDriveMember.project base o.units
  let leaves₀ := DriverDriveImplicit.install withMember v
  have ready : (sites).setup = .ok () :=
    readyAt io o.frame.output_transaction o.estimate s b (fresh b).1.output
  have start : (sites).inputs = .ok g := hit
  have implicitOk : (sites).implicitArgs g = .ok () :=
    DriverDriveImplicit.implicitArgs withMember v g ⟨scripts,rfl,rfl⟩
  have same : (sites).member g = .ok g := by
    change (DriverDriveMember.project base o.units).member g = _
    simp only [DriverDriveMember.project,member]
  have step : (j).expanded g = ((j).load g).bind (j).finish :=
    DriverDriveRefusal.expandedSite leaves₀ PC.files resolve display l
      (DriverDriveRefusal.ordinary DriverColdIntake.scope) g
  have ctx : ∀ e, (sites).context e = e :=
    DriverDriveRefusal.contextEq leaves₀ PC.files resolve display
      (DriverDriveRefusal.ordinary DriverColdIntake.scope)
  have tag (a : Answer ε) : tagged sites a = a := by cases a <;> simp [tagged,ctx]
  have loaded : (sites).prepare g = .ok p := load
  have ret : callFull sites = some (.returned (r.finish p)) := by
    simp only [fullResult,ready,start,implicitOk,same,expandedResult,loaded,Except.bind,tag]
    rfl
  have run : (j).run PC.files (words b) = r.finish p := by
    change linkFull sites = _
    apply Option.some.inj
    unfold linkFull
    rw [Option.some_get,ret]
    rfl
  refine ⟨⟨?_,hit,step,load⟩,ret,run⟩
  have expanded : (j).expand PC.files (words b) = .ok g := hit
  have ok : (j).load g = .ok p := load
  rw [run,expanded]
  change _ = (j).expanded g
  rw [step,ok]
  rfl

theorem workerError (e : ε) (bad : r.expand PC.files (words b) = .error e) :
    callFull sites = some (.dropped e) := by
  have ready : (sites).setup = .ok () :=
    readyAt io o.frame.output_transaction o.estimate s b (fresh b).1.output
  have start : (sites).inputs = .error e := bad
  rw [fullResult,ready,start]

/-- Raw argument agreement through the final invocation, including
the _36 passed at the prepopulation site and the optional handle
passed to the implicit-argument and population views. -/
theorem reached (tail : LinkRoutes.Calls (Bald.Types i τ))
    (layouts : bald_input_parse.Layouts σ) (wide : System.Platform.numBits = 64)
    (h : Prefix o r b σ src) :
    DriverStripParity.job b paths = pure (command b) ∧
    src.command PC.files (words b) = some (settings b,paths) ∧
    PC.files.read "out" = none ∧
    ∃ g p u w, Entry j PC.files (words b) g p ∧ r.settings g = settings b ∧
      (r.settings g).words = words b ∧ stripAll (r.settings g) = b ∧
      stripDebug (r.settings g) = false ∧ policies (stripDebug (r.settings g))
        (stripAll (r.settings g)) false = some (b,false,false) ∧
      prepare io (v g).transaction o.estimate (settings b) ((PC.files.read (command b).output).map ByteArray.size) =
        some (b,.ok (v g).layout) ∧
      (a₀).setup PC.files (words b) = .ok () ∧
      (o.after (v g).layout).layout_prepopulate = o.slot none ∧
      DriverDriveImplicit.original (v g) =
        some (v g,((settings b,false),(false,DriverPrepareLoaded.OutputKind.Executable,
          o.names,o.reports)),o.units g,none) ∧
      o.units g = [⟨"a.o",PC.first,u⟩,⟨"b.o",LinkShared.second,w⟩] ∧
      BaldStage.bytesOf u.file.data = PC.first ∧ BaldStage.bytesOf w.file.data = LinkShared.second ∧
      u.file.name = Aeneas.Std.toStr "a.o" ∧ w.file.name = Aeneas.Std.toStr "b.o" ∧
      p.files = [u,w] ∧ p.fileIndices = [0,1] ∧ p.undefined = [] ∧
      LinkRoutes.Ideal.objects (calls (Bald.front i src) tail) PC.files (words b) = some p.files ∧
      (∀ prev, Transfer o.worker o.arena (o.after (v g).layout) o.names o.reports p.files prev p) ∧
      callFull sites = some (.returned (r.finish p)) ∧ (j).run PC.files (words b) = r.finish p := by
  obtain ⟨g,u,w,hit,cfg,units,left,right,n₀,n₁,machine,dirs,ideal⟩ := batch o r b tail layouts h
  obtain ⟨load,t⟩ := population o r unsupported wide h.gnu h.executable h.silent g u w units dirs
  have member := (DriverDriveMember.returned s o.units units machine).1
  obtain ⟨entry,ret,run⟩ := handoff o r b io s resolve display unsupported g hit
    (h.scripts g hit) member _ load
  have absent := (fresh b).1.output
  refine ⟨(reference b).2.2.2.1,h.cmd,absent,g,_,u,w,entry,cfg,?_,?_,?_,?_,?_,
    readyAt io o.frame.output_transaction o.estimate s b absent,rfl,?_,units,left,right,
    n₀,n₁,rfl,rfl,h.noForced,ideal,t,ret,run⟩
  · rw [cfg]; rfl
  · rw [cfg]; exact (flags b).2.1
  · rw [cfg]; exact (flags b).2.2.1
  · rw [cfg,parsePolicy,Bool.and_false]
  · have outPath : (command b).output = "out" := by cases b <;> rfl
    rw [outPath,absent,Option.map_none,missing]
    rfl
  · rw [DriverDriveImplicit.originalArgs _ ⟨h.scripts g hit,rfl,rfl⟩]
    dsimp only [DriverColdIntake.view]
    rw [cfg,(flags b).2.2.1,h.gnu,h.executable]
    rfl

#print axioms preserve
#print axioms handoff
#print axioms workerError
#print axioms reached
end LinkReference.Equivalence.DriverIntakeBoth
