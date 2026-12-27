import DriverLivePopulation

namespace DriverLivePopulation
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std
open DriverEagerPopulation
open DriverLoadedObjects (View materialize indexed)
open LinkReference.Equivalence

variable {σ α : Type} [bald_input_materialize.Foreign σ] [bald_input_materialize.Calls σ]
  (v : View σ α) (par : bald_par.Par) (storage : Storage σ) (n : Names)
  {xs : List α} {flags : DriverQuietReports.Flags}

omit [bald_input_materialize.Calls σ] in
/-- At the actual engine dispatch, every typed eager coordinate
contains the full shared file at that index, including native names. -/
theorem dispatch (direct : Direct v xs) (small : xs.length ≤ U32.max) :
    let k := labels σ
    let r := roots σ n
    let args := DriverEagerSelected.args k r (.worker par) (.arena storage) (files v xs)
    let fit : (files v xs).length ≤ U32.max := by simpa [files] using small
    DriverEagerSelected.route k r (n.extra.map Operand.symbol) word
      (.worker par) (.arena storage) .records .analyze (files v xs) =
        .engine true .scanned args none ∧
    ∀ i : Nat, args.files[i]? = xs[i]?.map (fun a => .eager (.file (v.file a))) ∧
      (DriverEagerSelected.slice (files v xs) fit).val[i]? =
        xs[i]?.map (fun a => .Eager (.file (v.file a))) := by
  intro k r args fit
  refine ⟨DriverEagerSelected.scanned k r _ word _ _ _ _ _ rfl (splitNames n)
    (regular v direct),?_⟩
  intro i
  have pos := (DriverEagerSelected.coordinates k r (.worker par) (.arena storage)
    (files v xs) fit).2.2 i
  simpa [args,files,Function.comp_def] using pos

/-- Both typed projections read the same vector. The onepass operands
retain the file, not just the result of testing the archive-name bit.
Only the extraction slice gets the extra undefined names. -/
theorem handoff (silent : DriverQuietReports.Quiet flags)
    (direct : Direct v xs) (small : xs.length ≤ U32.max) :
    let c := calls v par storage n flags
    let args := DriverEagerSelected.args (labels σ) (roots σ n) (.worker par) (.arena storage)
      (files v xs)
    ∃ ys, materialize v par storage false false xs = some (ys,none) ∧
      ys.val = (xs.map v.file).map bald_input_materialize.bald_input_types.LoadedFile.Eager ∧
      ys.val.mapM payload = some (files v xs) ∧
      args.files = (files v xs).map DriverOnepassRoute.LoadedFile.eager ∧
      args.roots.undefined = (n.forced ++ n.extra).map Operand.symbol ∧
      args.roots.forced = c.undefined.map Operand.symbol ∧
      c.select xs = some { live := allLive xs, whyRecords := [] } ∧
      c.writeExtractionReports (allLive xs) [] = some [] ∧
      c.commandLineOK = true ∧ c.traceReturns xs (allLive xs) = true ∧
      c.materializePreIndexed xs (allLive xs) c.pre = indexed v par storage ys xs (allLive xs) c.pre ∧
      indexed v par storage ys xs (allLive xs) c.pre = some ⟨xs,[],List.range xs.length,[]⟩ := by
  have mat := _root_.DriverLoadedObjects.direct v par storage false false xs (small.trans (by scalar_tac))
  obtain ⟨reports,cmd,trace⟩ :=
    DriverQuietReports.returns silent (selecting v par storage n) rfl xs (allLive xs) []
  refine ⟨_,mat,alloc.vec.Vec.from_val _ _,?_,rfl,?_,?_,picked v par storage n direct small,
    reports,cmd,trace,?_,_root_.DriverLoadedObjects.eager v par storage _ xs _ (alloc.vec.Vec.from_val _ _)⟩
  · rw [alloc.vec.Vec.from_val,readBack]
  · simp [DriverEagerSelected.args,DriverEagerSelected.rootsView,roots,labels]
  · rw [show (calls v par storage n flags).undefined = n.forced from rfl]
    simp [DriverEagerSelected.args,DriverEagerSelected.rootsView,roots,labels]
  · simp only [calls,_root_.DriverLoadedObjects.production,show
      (quiet v par storage n flags).lld = false from rfl,
      show decide (DriverPrepareLoaded.OutputKind.Executable = .Relocatable) = false from rfl,mat]
    rfl

theorem population (silent : DriverQuietReports.Quiet flags)
    (direct : Direct v xs) (small : xs.length ≤ U32.max) :
    prepareLoaded (calls v par storage n flags) xs =
      some ⟨xs,List.range xs.length,[],[],none,[],none,n.forced,none,[],none⟩ := by
  have h : Ordinary (calls v par storage n flags) xs := by
    have ready := normal v par storage n silent direct small
    cases ready
    constructor <;> assumption
  obtain ⟨_,_,_,_,_,_,_,sel,reports,_,_,eq,run⟩ := handoff v par storage n silent direct small
  have mat := eq.trans run
  have size : (allLive xs).length = xs.length := List.length_replicate
  have cut : (allLive xs).take xs.length = allLive xs := List.take_of_length_le (Nat.le_of_eq size)
  have bounded := h.fits
  have wrap := Nat.mod_eq_of_lt bounded
  have keep := unchanged xs (List.range xs.length) xs.length (by simp) (by simp)
  have names : (calls v par storage n flags).undefined = n.forced := rfl
  simp [*, prepareLoaded, guard, h.missing, h.serial, h.gc, h.plan, h.diagnostics, h.history, h.mapOff,
    h.range, h.command, h.trace, h.gnu, h.native,
    h.newRun, h.disabled, recordMembers, h.patterns, h.frontiers]

#print axioms dispatch
#print axioms handoff
#print axioms population
end DriverLivePopulation
