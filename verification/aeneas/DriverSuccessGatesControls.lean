import DriverSuccessGates
import DriverDiagnosedBinderControls

/-! Use the existing PC32 witness. One post-bind alias changes Section
to Absolute. The gathered binding, the diagnostic job and the returned
writeback must therefore be tested separately. -/
namespace LinkReference.Equivalence.DriverSuccessGates.Controls
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverDiagnosedBinder DriverDiagnoseJoin DriverResolutionState
open DriverDiagnoseJoin.Controls DriverDiagClosed.Controls DriverDiagnosedBinder.Controls
open private before after trial from DriverDiagnoseJoinControls
open private home job from DriverDiagClosedControls
open private syms one from DriverBinderResultControls
open private checkedPath from DriverDiagnosedBinderControls
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

local instance : SharedTypes.Foreign Unit := SharedTypes.units Unit
local instance : bald_resolve_shard_state.Foreign Unit := ⟨Unit,Unit,Unit⟩

private def convert : Names Unit Unit := fun _ => ()
private def discarded := job true false true home

private def pcEntry : DriverDiagnosedBinder.Entry Unit Unit where
  mid := one false
  symbols := syms
  fields := fun _ _ _ => ok { before.res with has_common := true }
  eh := false
  pred := ⟨fun _ _ => fail .panic⟩
  keep := fun _ => fail .panic
  capture := fun _ => fail .panic
  args := before.args
  diagnostics := before.diagnostics

theorem nonempty :
    collect pcEntry = some before ∧
    diagnostic checkedPath before = some (actual before after) ∧
    @Job.call Unit _ checkedPath.installed (actual before after) =
      ok (.Ok (),after,writeback after) ∧
    (binding convert before).files = [[0#u32],[0#u32]] ∧
    kept before.args.discarded 0 1 = true := by
  let e := pcEntry
  let _ : Calls Unit := trial.installed
  obtain ⟨_,_,out⟩ := DriverDiagnoseJoin.Controls.changed
  have ran : e.resolve = ok (.Ok before.res) := by
    have old := DriverBinderResult.Controls.resolved false
    unfold DriverBinderResult.finish at old
    obtain ⟨l,gather,_⟩ := PartialLoop.bound old
    have flag : l.has_common = false := (bald_resolve_shard_state.gathered gather).2.2.2.trans rfl
    change DriverBinderResult.finish e.fields (one false) syms.deref = _
    simp only [DriverBinderResult.finish,e,pcEntry,gather,bind_ok,flag]
    rfl
  have done_ := (DriverBinderResult.returned e.eh (arguments before) e.pred e.keep e.capture
    e.symbols e.mid (DriverBinderResult.finish e.fields) before.res ran rfl rfl rfl).1
  refine ⟨?_,?_,out.success.call,rfl,rfl⟩
  · change ((e.returned before).bind fun result =>
      (DriverBinderResult.continueOk result).bind fun res =>
        some (⟨e.diagnostics,res,e.args⟩ : Job Unit)) = _
    change e.returned before = some (.Ok before.res) at done_
    rw [done_]
    rfl
  · have early : names checkedPath = ok (Slice.new String) := out.early
    have state : post checkedPath before before.res = some after := by
      rw [post,ordinary_route]
      rfl
    rw [diagnostic,state]
    simp only [Option.bind_eq_bind,Option.bind_some,early]
    rfl

theorem staleBinding :
    binding convert before ≠ binding convert (actual before after) := by
  intro eq
  have bad := congrArg (fun (b : BaldStage.Binding Unit) => b.globals[0]?.map (·.def)) eq
  change some (SharedTypes.bald_resolve_types.Definition.Section ⟨1#u32,1#u32⟩) =
    some (.Absolute 0#u64 0#u64 0#u8 false) at bad
  cases bad

theorem wrongMask :
    kept before.args.discarded ≠ kept discarded.args.discarded ∧
    (binding convert before).dropped ≠ (binding convert discarded).dropped ∧
    bald_undefined_collect.is_discarded discarded.args.discarded 0#usize 1#usize = ok true := by
  refine ⟨?_,?_,lookup discarded.args.discarded 0#usize 1#usize⟩
  · intro eq
    have bad : true = false := congrFun (congrFun eq 0) 1
    contradiction
  · intro eq
    have bad : false = true := congrFun (congrFun eq 0) 1
    contradiction

#print axioms nonempty
#print axioms staleBinding
#print axioms wrongMask
end LinkReference.Equivalence.DriverSuccessGates.Controls
