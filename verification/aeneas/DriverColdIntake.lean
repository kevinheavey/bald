import DriverColdIntakeLoad
import DriverDriveSetup

/-! Fresh GNU PC intake at the Bald worker boundary. The opaque fields of
Frame label the caller operands. The layout slot is filled at the setup
return. Projection of the command and expansion is external, including
the absence of implicit scripts. -/
namespace LinkReference.Equivalence.DriverColdIntake
open Aeneas Aeneas.Std
open DriverProductionRoot DriverProductionObserve DriverDriveSites
open DriverFreshExits (argv)
open DriverPositiveExample
open DriverLivePopulation (Names Storage)
open DriverPrepareLoaded (Frame)
open DriverDriveMember (Workers ReadPair Leading)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Disabled cache. The other probes are never run at the intake cut. -/
def cold : DriverFreshExits.State :=
  ⟨none,fun _ => false,false,fun _ => ⟨false,false,false,false,false⟩,[],[],false⟩

theorem scope : DriverUnifiedScope.Scope PC.files argv := DriverUnifiedScope.inhabited .caller

/-- The projections of the one call that cannot be obtained from the
raw file vector. The frame's incoming layout field is unused. -/
structure Operands (τ G X H : Type) [bald_input_materialize.Foreign τ] where
  frame : Frame X
  slot : Option H → X
  worker : X → bald_par.Par
  arena : X → Storage τ
  estimate : Option UInt64
  names : Names
  reports : DriverQuietReports.Flags
  positions : G → List UInt32
  objectBytes : G → UInt64
  scripts : G → List Unit
  units : G → Inputs (BaldStage.Parsed τ)

variable {τ G X H ε R D L Stage : Type} [bald_input_materialize.Foreign τ]
  {i : BaldStage.Inner} {src : Bald.Source τ} {x : BaldStage.Settings}
  {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  (o : Operands τ G X H)

def Operands.after (handle : Option H) : Frame X :=
  {o.frame with layout_prepopulate := o.slot handle}

abbrev Sites (i : BaldStage.Inner) (τ ε G R D L : Type) [bald_input_materialize.Foreign τ] :=
  Native (Bald.Types i τ) ε G (DriverEagerPopulation.Prepared (BaldStage.Parsed τ)) R D L

variable (r : Sites i τ ε G R D L) (debug : Bool)

/-- The two argument views on this command. No CLI input order or
sections script. Keep the actual expansion's scripts vector until
the no-script observation is supplied. -/
def view (g : G) : DriverIntakeJoin.View τ
    (BaldStage.Settings × Bool) (Bool × DriverPrepareLoaded.OutputKind × Names ×
      DriverQuietReports.Flags) H X :=
  ⟨(r.settings g,debug),(o.frame.ld_lld,o.frame.output_kind,o.names,o.reports),
    none,none,o.scripts g,o.positions g,o.units g,o.objectBytes g,none,
    o.frame.output_transaction,cold.cache⟩

/-- The remaining command/worker frontier. Only the two eager returns
are asked for names and direct archive words. -/
structure Prefix (σ : Type) [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
    (src : Bald.Source τ) (x : BaldStage.Settings) : Prop where
  words : x.words = argv
  gc : x.gc = false
  strip : x.finish.strip = .all
  icf : x.finish.icf = none
  finalLink : x.finish.relocatable = false
  forced : x.forced = []
  noForced : o.names.forced = []
  gnu : o.frame.ld_lld = false
  executable : o.frame.output_kind = .Executable
  silent : DriverQuietReports.Quiet o.reports
  reads : ReadPair i src PC.files x
  leading : Leading σ src PC.files x
  origins : ∀ j (h : j < paths.length) d u, PC.files.read paths[j] = some d →
    (Bald.front i src).eager x j paths[j] d = some u →
    (∃ fit : paths[j].toByteArray.size ≤ U32.max, u.file.name = toStr paths[j] fit) ∧
    (u.file.origin.archive_name_len.val = 0 ∨ u.file.origin.archive_name_len.val = 2147483648)
  workers : Workers r src PC.files x o.units
  scripts : ∀ g, r.expand PC.files argv = .ok g → o.scripts g = []

variable [bald_input_materialize.Calls τ] (unsupported : ε)

noncomputable def live : Sites i τ ε G R D L :=
  DriverLivePopulation.sites (parsed τ) (fun _ => o.worker o.frame.par)
    (fun _ => o.arena o.frame.input_context) o.names o.reports r o.units unsupported

/-- Supply the exact loaded obligation for every reached group by
identifying it with the one constructed by the live population proof.
The tail only witnesses the ideal object equation. -/
theorem ordered (tail : LinkRoutes.Calls (Bald.Types i τ))
    (wide : System.Platform.numBits = 64) (h : Prefix o r σ src x) :
    let l := live o r unsupported
    ∃ g p a b, r.expand PC.files argv = .ok g ∧ r.settings g = x ∧
      o.units g = [⟨"a.o",PC.first,a⟩,⟨"b.o",LinkShared.second,b⟩] ∧
      BaldStage.bytesOf a.file.data = PC.first ∧ BaldStage.bytesOf b.file.data = LinkShared.second ∧
      a.file.name = toStr "a.o" ∧ b.file.name = toStr "b.o" ∧
      l.load g = .ok p ∧ p.files = [a,b] ∧ p.fileIndices = [0,1] ∧
      LinkRoutes.Ideal.objects (calls (Bald.front i src) tail) PC.files argv = some p.files :=
  DriverLivePopulation.reached (T := Bald.Types i τ) (σ := τ)
    (front := Bald.front i src) (parsed τ) (fun _ => o.worker o.frame.par)
    (fun _ => o.arena o.frame.input_context) o.names r o.units unsupported tail wide
    h.silent h.reads h.origins h.workers

omit [bald_input_materialize.Calls τ] in
theorem direct (h : Prefix o r σ src x) (g : G) (start : r.expand PC.files argv = .ok g) :
    DriverLivePopulation.Direct (parsed τ) ((o.units g).map Raw.object) ∧
    (o.units g).length = 2 := by
  obtain ⟨k,a,b,u,w,hit,left,_,right,first,second,rows⟩ :=
    DriverDriveMember.ordered (DriverProductionObserve.fresh scope cold rfl).1
      h.reads o.units h.workers
  cases hit.symm.trans start
  rw [rows]
  refine ⟨?_,rfl⟩
  change DriverLivePopulation.Direct _ [Bald.stamp src.origin 0 u,Bald.stamp src.origin 1 w]
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact (h.origins 0 (by decide) a (Bald.stamp src.origin 0 u) left
      (congrArg (Option.map (Bald.stamp src.origin 0)) first)).2
  · exact (h.origins 1 (by decide) b (Bald.stamp src.origin 1 w) right
      (congrArg (Option.map (Bald.stamp src.origin 1)) second)).2

theorem loaded (wide : System.Platform.numBits = 64) (h : Prefix o r σ src x)
    (g : G) (start : r.expand PC.files argv = .ok g) :
    ∃ p, (live o r unsupported).load g = .ok p ∧ p.files = (o.units g).map Raw.object ∧
      p.fileIndices = [0,1] := by
  obtain ⟨dirs,len⟩ := direct o r h g start
  obtain ⟨p,load,files,ids⟩ := DriverLivePopulation.loaded (parsed τ)
    (fun _ => o.worker o.frame.par) (fun _ => o.arena o.frame.input_context)
    o.names r o.units unsupported wide h.silent g dirs
    (len.le.trans (by scalar_tac))
  exact ⟨p,load,files,ids.trans (congrArg List.range len)⟩


#print axioms scope
#print axioms ordered
#print axioms direct
#print axioms loaded
end LinkReference.Equivalence.DriverColdIntake
