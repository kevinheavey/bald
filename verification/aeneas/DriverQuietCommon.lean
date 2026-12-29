import DriverQuietCommonNumeric
import DriverCommonBridgeDiagnosis
import DriverQuietCommonSerial
import DriverQuietCommonReturn

/-! Supply the restored loan from the PC resolver, without a separate
diagnosis success, empty fold list or no-edit certificate. The material
columns correspond to the stores checked in DriverQuietCommonReturn.
Capture and entry assumptions are those of PostDispatch.direct, including
ordinary adjusted arguments, serial execution and the disabled timer. -/
noncomputable section
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverQuietCommon
open bald_undefined_diagnose
open DriverBinderResult DriverResolutionState DriverProductionRefusal
open DriverDiagClosed DriverDiagnoseJoin DriverResolvedStrong BindFinish
open DriverBinderQuiet (Predicate Script)
open DriverBinderInstall (Names)
open DriverProductionEligibility (ShardTable)
open bald_resolve_walk (Inputs Table Report)
open bald_resolve_shard_state (ShardLists)
open DriverCommonBridge
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ρ β δ α T R : Type} [bald_resolve_walk.Foreign ρ]
  [bald_resolve_shard_state.Foreign β] [bald_undefined_diagnose.Foreign δ] [SharedTypes.Foreign α]
  {tab : Table (σ := ρ) T} {log : Report (σ := ρ) R} {src : Inputs (σ := ρ)}
  {j : Job δ} {l : ShardLists} {first : Nat} {tables : List (ShardTable β)}
  {m : BaldStage.Match} {infos : Nat → Relr.Elf.Objects.FileInfo}
  {a : BaldStage.Program α} {on : Nat → bald_resolve_walk.Contents}
  (rows : bald_resolve_walk.Together src (on 0) a.files m pair [] infos infos)
  (ws : Fin 16 → Region tab log src β)
  (ids : Gathered j first tables (alloc.vec.Vec.deref (collect ws)) l)
  (symbols : Symbols)
  (q : Path δ) (eh : Bool) (pred : Predicate δ)
  (keep : Script δ → Result Bool) (capture : Script δ → Result Names)
  (script : j.args.script = none)

variable {aliased restored : BoundResolution δ}
  (empty : q.elf.dynamic.require_defined.val = []) (gnu : j.args.ld_lld = false)
  (aliasCall : q.sites.discarded_alias_values (arguments j) (assembled j l).res = some aliased)
  (aliases : Writes AliasWrite (assembled j l).res aliased)
  (discard : q.allocate = true → q.sites.discard_common (arguments j) aliased = some aliased)
  (refs : q.sites.check_script_discarded_references (arguments j) false
    (some none) aliased = some restored)
  (edits : Writes RestoreWrite aliased restored)
  (dynamic : q.sites.bind (arguments j) restored = some restored)
  (lto : q.sites.check (arguments j) none restored = some ())

variable {σ : Type} [bald_resolve_assign.Foreign σ]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {base : Nat → Nat} {final : List (Assign.Global (σ := σ))}

include rows ids symbols empty gnu aliasCall aliases discard refs edits dynamic lto in
/-- The command proof is for the actual stripped witness. The earlier
COMMON proof also covers plain argv. The input masks stay attached
to the same diagnostic job throughout both mutable loans. -/
theorem bridge (F : Type) (c : Columns) (force : Bool)
    (nonrel : j.args.relocatable = false)
    (order : m.slots = [0,1]) (same : Projection a j) (gc : a.settings.gc = false)
    (carried : Carried spell final src on base a.files a.binding)
    (few : first < 2^32) (grown : first ≤ final.length) (defined : ∀ g ∈ final, Defined g) :
    let bound := assembled j l
    let path := install q j eh pred keep capture script
    let liveJob := actual bound restored
    let out := store restored c
    AsksSystemFor DriverGnuDomain.inv DriverPositiveExample.PC.files
      (DriverGnuDomain.argv true DriverStripParity.Controls.paths) DriverPositiveExample.PC.program ∧
    Outcome path bound restored ∧
    out.file_globals.val.map (fun row => row.val) = a.binding.files ∧
    out.file_globals = bound.res.file_globals ∧
    out.has_common = false ∧ out.has_common = DriverPcCombine.pcCommon ∧
    captured liveJob = DriverPostApply.pair ∧
    DriverPostDispatch.toEdit F (captured liveJob) restored j.args.discarded =
      some (entry,[],restored,j.args.discarded) ∧
    Reaches F restored j.args.discarded force ∧ Reaches F out j.args.discarded force ∧
    start F path liveJob c force = some (entry,DriverPostEdit.negatives,[],out,j.args.discarded) ∧
    ∀ (seed : BaldStage.Addresses) (threads : Nat) (links : Nat → Nat → Bool),
      ∃! v : DriverPcSerial.Returned, DriverPcSerial.Produced seed threads 2 links force v ∧
        atBin F path liveJob c force ⟨v.1.outsecs,v.1.placements,DriverPcCombine.pcMerge⟩ =
          some ([],out,j.args.discarded,v) ∧
        out.file_globals = bound.res.file_globals ∧ out.has_common = false := by
  have h := DriverCommonBridge.diagnose rows ws ids symbols q eh pred keep capture script
    empty gnu aliasCall aliases discard refs edits dynamic lto true order same gc carried few grown defined
  obtain ⟨_,asked,_,_,_,_,_,_,_,outcome,numbers,_,_⟩ := h
  obtain ⟨_,agrees,clear,kept,exactLoan,moved,done⟩ :=
    diagnosed outcome gnu (same.gc.trans gc) F c force
  have cap := sameCapture (actual (assembled j l) restored) gnu (same.gc.trans gc) same.exe nonrel F
  exact ⟨asked,outcome,numbers,kept,clear,agrees,cap.1,cap.2,exactLoan,moved,done,
    supplied outcome gnu (same.gc.trans gc) F c force⟩

#print axioms bridge
end LinkReference.Equivalence.DriverQuietCommon
