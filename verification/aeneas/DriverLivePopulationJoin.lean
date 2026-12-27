import DriverLivePopulationResult
import DriverLoadedObjectsJoin

/-! At the preceding raw dispatch, identify the returned loaded vector
with the operands of both calls. The two projections of materialize in
Calls express a single successful response, with no intervening parse. -/
namespace DriverLivePopulation
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open DriverLoadedObjects (View Site indexed response)
open DriverPrepareLoaded
open Aeneas.Std

variable {σ α H : Type} [bald_input_materialize.Foreign σ] [bald_input_materialize.Calls σ]
  (v : View σ α) (worker : H → bald_par.Par) (arena : H → Storage σ)
  (n : Names) {flags : DriverQuietReports.Flags} (f : Frame H) {xs : List α}

theorem rawDispatch (wide : System.Platform.numBits = 64)
    (gnu : f.ld_lld = false) (exe : f.output_kind = .Executable)
    (silent : DriverQuietReports.Quiet flags) (direct : Direct v xs) (small : xs.length ≤ U32.max) :
    let d : Option (Site H α σ) := prepare_link_expanded f (xs.map RawInput.Object)
    let par := worker f.par
    let storage := arena f.input_context
    let c := calls v par storage n flags
    ∃ ys : Aeneas.Std.alloc.vec.Vec (DriverLoadedObjects.Loaded σ),
      response v worker arena d = some (ys.val,none) ∧
      ys.val.mapM payload = some (files v xs) ∧
      c.select xs = (selector par storage n).select (files v xs) ∧
      c.materializePreIndexed xs = indexed v par storage ys xs := by
  intro d par storage c
  have h := normal v par storage n silent direct small
  obtain ⟨ys,_,shape,res,index⟩ := DriverLoadedObjects.gnu v worker arena f wide gnu h
  rw [exe] at index
  refine ⟨ys,res,?_,?_,index⟩
  · rw [shape,readBack]
  · exact (picked v par storage n direct small).trans (mask v par storage n direct small).symm

#print axioms rawDispatch
end DriverLivePopulation
