import DriverBinderInstall
import DriverResolutionStateControls
import Batteries.Tactic.OpenPrivate

/-! Reuse the actual diagnosis fixture and the same projected sibling
calls. At the script boundary vary just the dropped test and the supplied
capture result. Also check a mutation that writes through _2 before ret. -/
open Aeneas Aeneas.Std Result Aeneas.Control Control_bald_script_rejected
namespace bald_undefined_diagnose.DriverBinderInstall.Controls
open DriverDiagLive.Controls DriverResolutionState
open private resolution from DriverDiagLiveControls
open private args unchanged identityWrites required from DriverResolutionStateControls
attribute [local instance] instForeignUnit_driverDiagLiveControls instCallsUnit_driverDiagLiveControls
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- Even failing closure bodies cannot interfere with the absent script. -/
theorem positive (eh : Bool) :
    fromBinder true false (binder eh (args true) rfl (fun _ => fail .panic)
      (fun _ => fail .panic) id id) unchanged (args true) (resolution true) = some (resolution true) ∧
    diagnose_live_undefined .alone () (resolution true) (args true) =
      ok (.Ok (),resolution true,fun later => { resolution true with file_globals := later.file_globals }) := by
  have h := DriverBinderInstall.ordinary true false eh id id unchanged (args true)
    (fun _ => fail .panic) (fun _ => fail .panic) (resolution true) (resolution true)
    (resolution true) rfl (by decide) rfl rfl rfl (identityWrites fun _ => .inl rfl) (fun _ => rfl)
    rfl (identityWrites fun _ => .inl rfl) rfl rfl required () rfl rfl rfl rfl rfl rfl
  exact ⟨h.1,h.2.2.2.2⟩

private def entry : Item :=
  ⟨alloc.vec.Vec.from [120#u8] (by scalar_tac),⟨none,true,0#u8,0#u8⟩⟩
private def single : Names := alloc.vec.Vec.from [entry] (by scalar_tac)
private def present : UndefinedDiagnosticInputs (σ := Unit) := {args true with script := some ()}
private def capture (_ : Unit) : Result Names := ok single

/-- On a present script switch has_dropped from false to true. The
capture callback gives one rejected symbol x. This must expose the
lookup path, never a certificate for the empty iteration. -/
theorem dropped (eh : Bool) :
    writeback eh present (fun _ => ok false) capture (resolution true) = some (resolution true) ∧
    rejected present.script (fun _ => ok true) capture = ok single ∧
    writeback eh present (fun _ => ok true) capture (resolution true) = none ∧
    (∃ it, read fn_install single = ok (some entry,it)) ∧
    Returns fn_install (view (some entry)) populated := by
  have skip : rejected present.script (fun _ => ok false) capture = ok (alloc.vec.Vec.new Item) := by
    simp [present,rejected,core.option.Option.filter,core.option.Option.unwrap_or_default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  have take : rejected present.script (fun _ => ok true) capture = ok single := by
    simp [present,rejected,core.option.Option.filter,core.option.Option.unwrap_or_default,capture]
  refine ⟨?_,take,?_,nextSome single entry [] rfl,(lookupReached entry).1⟩
  · simp only [writeback,linked,Option.bind_eq_bind,Option.bind_some,Result.match.ok,skip,emptyBody]
  · simp only [writeback,linked,Option.bind_eq_bind,Option.bind_some,Result.match.ok,take,
      nonemptyBody single entry [] rfl]

/-- Keep the same control edges but add an assignment to has_common
on the return block. Checking only the path would miss this change. -/
def edited := fn_install.set! 8 (some ⟨[.assign "(*_2).has_common" "const true"],.ret⟩)

theorem rejectWrite :
    traces edited (view none) 10 = some [exhausted] ∧
    execute edited (alloc.vec.Vec.new Item) (resolution true) = ok none := by
  have eq : read edited (alloc.vec.Vec.new Item) = read fn_install (alloc.vec.Vec.new Item) := rfl
  have h := (nextNone (alloc.vec.Vec.new Item) (alloc.vec.Vec.new Item)).mpr ⟨rfl,rfl⟩
  refine ⟨rfl,?_⟩
  simp only [execute,eq,h,bind_ok]
  rfl

#print axioms positive
#print axioms dropped
#print axioms rejectWrite
end bald_undefined_diagnose.DriverBinderInstall.Controls
