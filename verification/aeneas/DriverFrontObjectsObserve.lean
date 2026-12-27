import DriverFrontObjects

/-! Handoff to the native intake. The serial worker list is independent
of the strip bit. DriverProductionObserve.Reads fixes argv to the stripped
invocation, so only its specialization below uses that interface. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverFrontObjects
open DriverFrontRoot DriverPositiveExample DriverProductionRoot
open DriverNativeArgv (Cut)
open DriverCommandInit (Reached)
open DriverOptionsFinish (PS)
open DriverReadRanks (Context)
open DriverProductionObserve (groups serialGroups)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {ρ : Type} [bald_output_apply_types.Foreign ρ]
  {τ D R : Type} [bald_args_types.Foreign τ]
  {strip word diag banner rejected} {c : Cut D R} {r : Reached D R}
  {s t : PS Unit} {n : Usize}
  {ctx : Context Sample.World ρ} {a b : Bald.Object ρ} {keys : Keys}
  {h : Arrival (τ := τ) strip word diag banner rejected c r s n t}

theorem Loaded.groups_eq (w : Loaded h ctx a b keys) (i : BaldStage.Inner) :
    (groups (Bald.front i (source h ctx)) PC.files (output strip t)).mapM id =
      some (raw ctx a b) := by
  exact (serialGroups (front := Bald.front i (source h ctx)) (fs := PC.files)
    (x := output strip t)).trans (w.batch i).run

theorem Loaded.reads {start : Arrival (τ := τ) true word diag banner rejected c r s n t}
    (w : Loaded start ctx a b keys) (i : BaldStage.Inner) :
    DriverProductionObserve.Reads (Bald.front i (source start ctx)) PC.files
      (output true t) (fun u => BaldStage.bytesOf u.file.data) := by
  have cmd := w.native
  rw [start.start.input] at cmd
  refine ⟨cmd,?_⟩
  rintro (_ | _ | j) hj data found
  · have eq : PC.first = data := Option.some.inj found
    subst data
    exact ⟨_,congrArg (Option.map (tagged ctx 0)) w.caller.parsed,w.caller.bytes⟩
  · have eq : LinkShared.second = data := Option.some.inj found
    subst data
    exact ⟨_,congrArg (Option.map (tagged ctx 1)) w.callee.parsed,w.callee.bytes⟩
  · simp [DriverProductionObserve.paths] at hj

/-- Unfold the successful worker route through the same live vector
for any external constructor of eager files. -/
theorem Loaded.traversed (w : Loaded h ctx a b keys) {i : BaldStage.Inner}
    (tail : LinkRoutes.Calls (Bald.Types i ρ))
    {β : Type} (load : bald_output_apply_types.bald_input_types.ObjectFile (σ := ρ) → β)
    (mask : Slice Bool) (size : mask.val.length = 2) :
    DriverReadJoin.Traversed (workerReader ctx) (command h) i tail load (raw ctx a b) mask := by
  have len : (raw ctx a b).length = mask.val.length :=
    (expand_iff.mp (w.batch i).run).1.trans size.symm
  have fit : ((((raw ctx a b).map Raw.object).map BaldStage.Parsed.file).map load).length ≤
      Std.Usize.max := by
    simp only [List.length_map]
    exact len.le.trans mask.property
  exact ⟨fit,DriverProductionMaterialize.loaded (Bald.production (source h ctx) tail)
    Raw.object BaldStage.Parsed.file load (raw ctx a b) mask len fit⟩

#print axioms Loaded.groups_eq
#print axioms Loaded.reads
#print axioms Loaded.traversed
end LinkReference.Equivalence.DriverFrontObjects
