import DriverLivePopulationJoin
import DriverLivePopulationIntake
import DriverIntakeJoinRun

/-! Keep the actual loaded vector between the materialize_partial
dispatch, engine and indexed call. In particular the vector supplied to
consume is the one returned at this dispatch. -/
namespace LinkReference.Equivalence.DriverColdIntake
open Aeneas Aeneas.Std DriverPrepareLoaded DriverEagerPopulation
open _root_.DriverLoadedObjects (View Site response consume materialize indexed)
open DriverLivePopulation (Storage Names Direct files Operand)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {τ : Type} [bald_input_materialize.Foreign τ]

/-- Both extractions use SharedTypes. Reinstalling a returned file
retains its occurrence's delayed relocation rows. -/
def parsed (τ : Type) [bald_input_materialize.Foreign τ] : View τ (BaldStage.Parsed τ) :=
  ⟨fun a => a.file,fun a f => {a with file := f},fun _ => rfl,fun _ _ => rfl⟩

private theorem replaceAt {α : Type} (c : Calls α) (xs : List α)
    (run : List α → List Bool → Bool → Option (Materialized α))
    (h : c.materializePreIndexed xs = run xs) :
    prepareLoaded {c with materializePreIndexed := run} xs = prepareLoaded c xs := by
  simp only [prepareLoaded,h]

variable [bald_input_materialize.Calls τ] {X : Type}
  (worker : X → bald_par.Par) (arena : X → Storage τ)
  (f : Frame X) (n : Names) (options : DriverQuietReports.Flags)
  (xs : List (BaldStage.Parsed τ))

local notation "v" => parsed τ
local notation "par" => worker f.par
local notation "store" => arena f.input_context

def Transfer (prior : Unclaimed) (population : DriverEagerPopulation.Prepared (BaldStage.Parsed τ)) : Prop :=
    let d : Option (Site X (BaldStage.Parsed τ) τ) :=
      prepare_link_expanded f (xs.map RawInput.Object)
    let result := response v worker arena d
    let c := DriverLivePopulation.calls v par store n options
    let args := DriverEagerSelected.args (DriverLivePopulation.labels τ) (DriverLivePopulation.roots τ n)
      (.worker par) (.arena store) (files v xs)
    ∃ ys, materialize v par store false false xs = some (ys,none) ∧
      result = some (ys.val,none) ∧
      ys.val = (xs.map (parsed τ).file).map bald_input_materialize.bald_input_types.LoadedFile.Eager ∧
      ys.val.mapM DriverLivePopulation.payload = some (files v xs) ∧
      DriverEagerSelected.route (DriverLivePopulation.labels τ) (DriverLivePopulation.roots τ n)
        (n.extra.map Operand.symbol) DriverLivePopulation.word
        (.worker par) (.arena store) .records .analyze (files v xs) =
          .engine true .scanned args none ∧
      args.files = (files v xs).map DriverOnepassRoute.LoadedFile.eager ∧
      args.roots.undefined = (n.forced ++ n.extra).map Operand.symbol ∧
      args.roots.forced = n.forced.map Operand.symbol ∧
      c.select xs = (DriverLivePopulation.selector par store n).select (files v xs) ∧
      c.select xs = some {live := allLive xs, whyRecords := []} ∧
      c.writeExtractionReports (allLive xs) [] = some [] ∧
      c.commandLineOK = true ∧ c.traceReturns xs (allLive xs) = true ∧
      c.materializePreIndexed xs = indexed v par store ys xs ∧
      indexed v par store ys xs (allLive xs) c.pre = some ⟨xs,[],List.range xs.length,[]⟩ ∧
      prepareLoaded c xs = some population ∧ population.undefined = n.forced ∧
      population.archiveCounts = [] ∧
      atJoin d result (consume v worker arena f c xs prior result) = some ⟨population,none⟩

/-- Use the full population record from the quiet caller, including its
empty counts. The assignment overwrites even a nonempty prior IR slot. -/
theorem transfer (wide : System.Platform.numBits = 64)
    (gnu : f.ld_lld = false) (exe : f.output_kind = .Executable)
    (silent : DriverQuietReports.Quiet options)
    (direct : Direct v xs) (small : xs.length ≤ U32.max) (prior : Unclaimed) :
    Transfer worker arena f n options xs prior
      ⟨xs,List.range xs.length,[],[],none,[],none,n.forced,none,[],none⟩ := by
  unfold Transfer
  intro d result c args
  let p : DriverEagerPopulation.Prepared (BaldStage.Parsed τ) :=
    ⟨xs,List.range xs.length,[],[],none,[],none,n.forced,none,[],none⟩
  have norm := DriverLivePopulation.normal v par store n silent direct small
  obtain ⟨ys,mat,shape,res,index⟩ :=
    _root_.DriverLoadedObjects.gnu v worker arena f wide gnu norm
  rw [exe] at mat index
  have m : materialize v par store false false xs = some (ys,none) := mat
  have eq : c.materializePreIndexed xs = indexed v par store ys xs := index
  have pop : prepareLoaded c xs = some p :=
    DriverLivePopulation.population v par store n silent direct small
  obtain ⟨_,_,_,_,coords,undef,forced,sel,reports,cmd,trace,_,_⟩ :=
    DriverLivePopulation.handoff v par store n silent direct small
  refine ⟨ys,m,res,shape,?_,(DriverLivePopulation.dispatch v par store n direct small).1,
    coords,undef,forced,sel.trans (DriverLivePopulation.mask v par store n direct small).symm,
    sel,reports,cmd,trace,eq,_root_.DriverLoadedObjects.eager v par store ys xs c.pre shape,
    pop,rfl,rfl,?_⟩
  · rw [shape,DriverLivePopulation.readBack]
  · have use := (replaceAt c xs (indexed v par store ys) eq).trans pop
    have responseEq : result = some (ys.val,none) := res
    dsimp only [d]
    rw [assignment,responseEq]
    simp only [consume,Option.bind_eq_bind,Option.bind,dite_eq_left ys.property]
    have same : alloc.vec.Vec.from ys.val ys.property = ys :=
      alloc.vec.Vec.ext _ _ (alloc.vec.Vec.from_val _ _)
    rw [same,use]
    rfl

#print axioms parsed
#print axioms transfer
end LinkReference.Equivalence.DriverColdIntake
