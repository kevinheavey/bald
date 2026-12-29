import DriverLoadedEntryLive
import DriverReadJoinSnapshots

/-! Two reads of the same provider through the same borrowed path.
A successful live materialization must neither swap nor alias the rows. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverLoadedEntry.Controls
open DriverProductionRoot DriverReadRanks DriverScopeDisk
open DriverProductionCarry (Kept keptForeign)
open DriverEagerPopulation (prepareLoaded)
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

private abbrev World := Kept Sample.World
local instance : bald_input_materialize.Foreign World :=
  { keptForeign Sample.World with type0 := Unit, type1 := Unit, type2 := Unit }
local instance : bald_input_materialize.Calls World :=
  ⟨fun _ => .ok (), fun _ _ _ _ => .fail .undef⟩

inductive Model where | unit
local instance : bald_input_rank.Foreign Model := ⟨Unit⟩

private def arg : bald_input_rank.bald_args_common.Input (σ := Model) :=
  ⟨.File (.Borrowed (toStr "a.o")),true,false,false,false,false,false,false,false,true,0#u32⟩

private def twice : Groups.InputsOf Model := (Array.make 2#usize [arg,arg]).to_slice

private def context : Context Sample.World World :=
  ⟨.alone,Sample.storage,(DriverReadJoin.sampleReader .alone (fun _ x => x)).views⟩

private def flags : DriverQuietReports.Flags := { entry := some "_start" }
private def names : DriverLivePopulation.Names := ⟨[],[],by scalar_tac⟩
private noncomputable def live := DriverLivePopulation.calls (parsed World) .alone Sample.storage names flags

variable (settings : LinkReference.Command.State → BaldStage.Settings)
  (i : BaldStage.Inner) (tail : LinkRoutes.Calls (i.types World))

include settings i tail in
theorem repeatedProvider (wide : System.Platform.numBits = 64) :
    let disk := DriverUnifiedScope.snapshot .repeated
    ∃ u v pop, (∀ time : DirectInputOrder.Index ["a.o","a.o"] → Time,
      DriverOriginPair.workers context disk twice time =
        some (DriverOriginPair.raw "a.o" "a.o" LinkShared.second LinkShared.second u v)) ∧
      u.file.name = v.file.name ∧ u.file.origin ≠ v.file.origin ∧
      prepareLoaded live [u,v] = some pop ∧ pop.fileIndices = [0,1] ∧
      pop.files = [u,v] ∧ pop.files ≠ [v,u] ∧ pop.files ≠ [u,u] := by
  intro disk
  have h := original .repeated
  have domain : DriverGnuDomain.Domain disk (DriverGnuDomain.argv true ["a.o","a.o"]) := by
    refine ⟨true,["a.o","a.o"],rfl,by decide,by decide,?_⟩
    intro p mem
    have eq : p = "a.o" := by simpa using mem
    subst p
    exact ⟨by decide +kernel,by decide +kernel,h.knownA,_,h.readA,DriverGnuDomain.callee⟩
  have ok : DriverReadJoin.Ready disk ["a.o","a.o"] := by
    intro n hn
    match n with
    | 0 | 1 => exact DriverOriginPair.ready h 0 (by decide)
    | n+2 => simp at hn
  have one : DriverOriginPair.Direct arg "a.o" :=
    ⟨⟨by rw [Std.U32.max_eq]; decide +kernel,rfl⟩,rfl⟩
  have args : List.Forall₂ DriverOriginPair.Direct twice.val ["a.o","a.o"] :=
    .cons one (.cons one .nil)
  obtain ⟨u,v,_,made⟩ :=
    DriverOriginPair.pair settings i tail context wide rfl domain ok args h.readA h.readA
  obtain ⟨same,distinct⟩ := DriverOriginPair.identities made.left made.right
  have silent : DriverQuietReports.Quiet flags := by constructor <;> rfl
  have run := DriverLivePopulation.population (parsed World) .alone Sample.storage names silent
    (directPair made) (show 2 ≤ U32.max by scalar_tac)
  have apart : u ≠ v := fun eq => distinct (congrArg (fun x => x.file.origin) eq)
  refine ⟨u,v,_,made.calls,same.mpr rfl,distinct,run,rfl,rfl,?_,?_⟩
  · exact fun rev => apart (List.cons.inj rev).1
  · exact fun dup => apart (List.cons.inj (List.cons.inj dup).2).1.symm

#print axioms repeatedProvider
end LinkReference.Equivalence.DriverLoadedEntry.Controls
