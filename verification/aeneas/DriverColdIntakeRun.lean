import DriverColdIntake

/-! One projected caller. The setup leaf, argument view, native load
and both caller equations all use the same operands. The external
continuation begins at finish on the reached population. -/
namespace LinkReference.Equivalence.DriverColdIntake
open Aeneas Aeneas.Std
open DriverProductionRoot DriverProductionObserve DriverDriveSites
open DriverPositiveExample
open DriverFreshExits (argv)
open DriverDriveSetup (Output install prepopulate)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
attribute [local irreducible] callFull callExpanded DriverDriveImplicit.original
  DriverDriveMember.call prepopulate

variable {τ G X H ε R D L Stage : Type} [bald_input_materialize.Foreign τ]
  {i : BaldStage.Inner} {src : Bald.Source τ} {x : BaldStage.Settings}
  {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  (o : Operands τ G X H) (r : Sites i τ ε G R D L) (debug : Bool)
  (io : Output ε H X Stage) (s : Aux ε G) (resolve : String → String) (display : ε → String)

def setup := install io o.frame.output_transaction debug o.estimate s

def aux := DriverIntakeJoin.aux (setup o debug io s) (view o r debug) PC.files resolve display

/-- No premise on staging, layout allocation, the old setup or either
strip_debug setting. The same transaction survives the original view. -/
theorem before (h : Prefix o r σ src x) (g : G) (start : r.expand PC.files argv = .ok g) :
    let a := view o r debug g
    prepopulate io a.transaction debug o.estimate ((PC.files.read "out").map ByteArray.size) =
      some (.ok a.layout) ∧
    (o.after a.layout).layout_prepopulate = o.slot none ∧
    (aux o r debug io s resolve display).setup PC.files argv = .ok () ∧
    DriverDriveImplicit.original a =
      some (a,((r.settings g,debug),(false,DriverPrepareLoaded.OutputKind.Executable,
        o.names,o.reports)),o.units g,none) := by
  intro a
  refine ⟨DriverDriveSetup.fresh io o.frame.output_transaction debug o.estimate,rfl,
    DriverDriveSetup.callerReady io o.frame.output_transaction debug o.estimate s,?_⟩
  rw [DriverDriveImplicit.originalArgs a ⟨h.scripts g start,rfl,rfl⟩]
  dsimp only [a,view]
  rw [h.gnu,h.executable]
  rfl

variable [bald_input_materialize.Calls τ] (unsupported : ε)

noncomputable def caller :=
  project (live o r unsupported) (aux o r debug io s resolve display) PC.files

local notation "j" => caller o r debug io s resolve display unsupported
local notation "l" => live o r unsupported
local notation "a₀" => aux o r debug io s resolve display

noncomputable def intake (layouts : bald_input_parse.Layouts σ)
    (wide : System.Platform.numBits = 64) (h : Prefix o r σ src x) :
    Intake j (Bald.front i src) PC.files x :=
  DriverIntakeJoin.intake (setup o debug io s) (view o r debug) resolve display l
    layouts scope (state := cold) rfl h.reads h.leading h.workers
    (fun g hit => ⟨h.scripts g hit,rfl,rfl⟩)
    (DriverDriveSetup.callerReady io o.frame.output_transaction debug o.estimate s)
    fun g hit => by
      obtain ⟨p,ok,objs,_⟩ := loaded o r unsupported wide h g hit
      exact ⟨p,ok,objs⟩

/-- Relate the full native load payload, not only its files projection,
to the response and the join after prepare_population. -/
theorem responseAt (wide : System.Platform.numBits = 64) (h : Prefix o r σ src x)
    (g : G) (hit : r.expand PC.files argv = .ok g)
    (p : DriverEagerPopulation.Prepared (BaldStage.Parsed τ)) (ok : (l).load g = .ok p)
    (prior : DriverPrepareLoaded.Unclaimed) :
    Transfer o.worker o.arena (o.after (view o r debug g).layout)
      o.names o.reports ((o.units g).map Raw.object) prior p := by
  obtain ⟨dirs,len⟩ := direct o r h g hit
  let xs := (o.units g).map Raw.object
  have small : xs.length ≤ U32.max := by
    rw [show xs.length = 2 from (List.length_map ..).trans len]
    scalar_tac
  have pop := DriverLivePopulation.population (parsed τ) (o.worker o.frame.par)
    (o.arena o.frame.input_context) o.names h.silent dirs small
  unfold DriverLivePopulation.calls at pop
  simp only [live,DriverLivePopulation.sites,DriverLoadedObjects.sites,eagerSites] at ok
  erw [pop] at ok
  cases ok
  exact transfer o.worker o.arena (o.after (view o r debug g).layout)
    o.names o.reports xs wide h.gnu h.executable h.silent dirs small prior

/-- The full non-relocatable trace reaches exactly this population.
Both zero-based indices, raw paths, file names, buffers and row carriers
survive through finish, including if finish returns a native error. -/
theorem reached (tail : LinkRoutes.Calls (Bald.Types i τ))
    (layouts : bald_input_parse.Layouts σ) (wide : System.Platform.numBits = 64)
    (h : Prefix o r σ src x) :
    ∃ g p u w, Entry j PC.files argv g p ∧ r.settings g = x ∧
      x.words = argv ∧ x.gc = false ∧ x.finish.strip = .all ∧ x.finish.icf = none ∧
      x.finish.relocatable = false ∧ x.forced = [] ∧ o.names.forced = [] ∧
      o.units g = [⟨"a.o",PC.first,u⟩,⟨"b.o",LinkShared.second,w⟩] ∧
      BaldStage.bytesOf u.file.data = PC.first ∧ BaldStage.bytesOf w.file.data = LinkShared.second ∧
      u.file.name = toStr "a.o" ∧ w.file.name = toStr "b.o" ∧
      p.files = [u,w] ∧ p.fileIndices = [0,1] ∧
      LinkRoutes.Ideal.objects (calls (Bald.front i src) tail) PC.files argv = some p.files ∧
      prepopulate io (view o r debug g).transaction debug o.estimate
        ((PC.files.read "out").map ByteArray.size) = some (.ok (view o r debug g).layout) ∧
      DriverDriveImplicit.original (view o r debug g) =
        some (view o r debug g,((x,debug),(false,DriverPrepareLoaded.OutputKind.Executable,
          o.names,o.reports)),o.units g,none) ∧
      (∀ prior, Transfer o.worker o.arena (o.after (view o r debug g).layout)
        o.names o.reports p.files prior p) ∧
      callFull (leaves l a₀ PC.files argv) = some (.returned (r.finish p)) ∧
      (j).run PC.files argv = r.finish p := by
  obtain ⟨g,p,u,w,hit,settings,rows,left,right,one,two,load,files,ids,ideal⟩ :=
    ordered o r unsupported tail wide h
  let t := DriverColdIntake.intake o r debug io s resolve display unsupported layouts wide h
  have entry : Entry j PC.files argv g p := ⟨t.run,hit,t.expanded g hit,load⟩
  have ret := (DriverIntakeJoin.handoff (setup o debug io s) (view o r debug) PC.files
    resolve display l layouts scope (state := cold) rfl h.reads h.leading h.workers
    (fun k start => ⟨h.scripts k start,rfl,rfl⟩)
    (DriverDriveSetup.callerReady io o.frame.output_transaction debug o.estimate s) g hit).2.1
  rw [load] at ret
  obtain ⟨warm,_,_,args⟩ := before o r debug io s resolve display h g hit
  rw [settings] at args
  refine ⟨g,p,u,w,entry,settings,h.words,h.gc,h.strip,h.icf,h.finalLink,h.forced,h.noForced,
    rows,left,right,one,two,files,ids,ideal,warm,args,?_,ret,entry.result⟩
  have objs : p.files = (o.units g).map Raw.object := by rw [rows,files]; rfl
  rw [objs]
  exact responseAt o r debug unsupported wide h g hit p load

#print axioms before
#print axioms DriverColdIntake.intake
#print axioms responseAt
#print axioms reached
end LinkReference.Equivalence.DriverColdIntake
