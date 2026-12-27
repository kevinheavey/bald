import DriverDiagnosedBinder
import DriverBinderResultControls
import DriverDiagnoseJoinControls

/-! The two-object PC32 walk supplies both the winning row and the
COMMON bit of a singleton shard. Exercise the actual partial closure
with a nonempty symbol borrow and a real alias write footprint. -/
namespace LinkReference.Equivalence.DriverDiagnosedBinder.Controls
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverResolutionState DriverDiagnoseJoin
open DriverDiagnoseJoin.Controls DriverDiagClosed.Controls
open private before after trial stale zeroed from DriverDiagnoseJoinControls
open private file job home from DriverDiagClosedControls
open DriverBinderResult.Controls
open private syms one from DriverBinderResultControls
open SymbolStepCases (list)
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

local instance : bald_resolve_shard_state.Foreign Unit := ⟨Unit,Unit,Unit⟩

private def entry (j : Job Unit) (flag : Bool) : Entry Unit Unit where
  mid := one flag
  symbols := syms
  fields := fun _ _ _ => ok { j.res with has_common := true }
  eh := false
  pred := ⟨fun _ _ => fail .panic⟩
  keep := fun _ => fail .panic
  capture := fun _ => fail .panic
  args := j.args
  diagnostics := j.diagnostics

private def changed (r : Res Unit) : Bool :=
  match r.globals.val with
  | [g] => match g.def with
    | .Absolute n size ty false =>
      n == 0#u64 && size == 0#u64 && ty == 0#u8 && g.rank == 3#u8 && g.strong == 3#u32
    | _ => false
  | _ => false

/-- The reference check accepts only the changed row. -/
private def checkedPath := { trial with sites := { trial.sites with
  check_script_discarded_references := fun _ shared script r =>
    if !shared && script.isSome && changed r then some r else none } }

private def runPC : Option Bool := do
  let files := list [file true false false,file false true false]
  let table := { SymbolStepCases.table with number := fun s _ _ => ok (⟨1#usize,0#u32,false⟩,s) }
  let .ok (some g,_,notes,[]) := (bald_resolve_walk.walk_shard table SymbolStepCases.reports
      ⟨files,list [none,none],⟨false,false⟩⟩ none (list [])
      ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ []).match | none
  let .Section s := g.def | none
  let row := { UndefinedCandidatesCases.global g.rank g.strong with «def» := .Section ⟨s.file,s.sym⟩ }
  let j := stale (job true false false row)
  let e := entry j notes.saw_common
  let bound ← e.read
  let [b] := bound.res.globals.val | none
  let .Section src := b.def | none
  let .ok (some (.ok (.Ok (),r,back))) := (invoke e checkedPath bound e.resolve).match | none
  let later := back { before.res with file_globals := alloc.vec.Vec.new _ }
  return src.file.val == 1 && src.sym.val == 1 && b.rank == 3#u8 && b.strong == 3#u32 &&
    !bound.res.has_common && r.file_globals.val.map (·.val) == [[0#u32],[0#u32]] &&
    changed r && changed later && later.file_globals.val.isEmpty

#guard runPC == some true
#guard (post checkedPath before before.res).isSome
#guard (atDiagnosis checkedPath.sites (arguments before)
  [.references,.aliases,.common,.dynamic,.lto,.diagnose] before.res).isNone

/-- Changing a section winner's visibility without a corresponding
eligible restoration is forbidden even if the rank stays three. -/
theorem wrongWrite :
    ¬ Writes OrdinaryWrite before.res
      { after with globals := alloc.vec.Vec.from [{ zeroed with visibility := 2#u8 }] (by scalar_tac) } := by
  intro h
  obtain ⟨old,hit,edit⟩ := h.slot 0 { zeroed with visibility := 2#u8 } rfl
  have eq : home = old := Option.some.inj hit
  subst old
  rcases edit with (eq | ⟨_,eq⟩) | (eq | ⟨eligible,_⟩)
  · cases eq
  · have bad := congrArg (fun g => g.visibility) eq
    exact absurd (show 2#u8 = 0#u8 from bad) (by decide)
  · cases eq
  · simp [home] at eligible

-- Use a distinguishable error even though the extraction erases anyhow.
#guard (match (both (ok (.Err (37 : Nat))) (fun (_ : Unit) => none)
    (fun _ => (fail .panic : Result (Option (core.result.Result Unit Nat))))).match with
  | .ok (some (.Err 37)) => true
  | _ => false)

/-- Kernel witness for the singleton merge through both question marks,
with the nonempty symbol borrow, stale constructor flag and changed
diagnostic row. Reuse only the gather execution of the shard control. -/
theorem nonempty :
    let e := entry before false
    e.symbols.val.length = 1 ∧ e.read = some before ∧ before.res ≠ after ∧
    invoke e checkedPath before e.resolve =
      ok (some (.ok (.Ok (),after,fun later => { after with file_globals := later.file_globals }))) := by
  let e := entry before false
  have old := DriverBinderResult.Controls.resolved false
  unfold DriverBinderResult.finish at old
  obtain ⟨l,gather,_⟩ := PartialLoop.bound old
  have flag : l.has_common = false := (bald_resolve_shard_state.gathered gather).2.2.2.trans rfl
  have ran : e.resolve = ok (.Ok before.res) := by
    change DriverBinderResult.finish e.fields (one false) syms.deref = _
    simp only [DriverBinderResult.finish,e,entry,gather,bind_ok,flag]
    rfl
  obtain ⟨_,ne,out⟩ := DriverDiagnoseJoin.Controls.changed
  refine ⟨rfl,?_,ne,?_⟩
  · change e.read = some before
    rw [Entry.read,ran]
    rfl
  have routeOk : post checkedPath before before.res = some after := by
    rw [post,ordinary_route]
    rfl
  have resumed : resume e checkedPath before e.resolve = ok (some (.Ok after)) := by
    have body := (DriverBinderResult.returned e.eh (arguments before) e.pred e.keep e.capture
      e.symbols e.mid (fun _ _ => ok (.Ok before.res : core.result.Result _ anyhow.Error))
      before.res rfl rfl rfl rfl).1
    rw [resume,ran,proceed _ _ _ _ body,routeOk]
    rfl
  have absent : DriverBinderInstall.rejected before.args.script e.keep e.capture = ok (alloc.vec.Vec.new _) :=
    DriverBinderInstall.absent _ _
  have early : names checkedPath = ok (Slice.new String) := out.early
  change invoke e checkedPath before e.resolve = _
  simp only [invoke,absent,bind_tc_ok,resumed,early]
  change (@Job.call Unit _ trial.installed (actual before after) >>= _) = _
  let _ : Calls Unit := trial.installed
  rw [out.success.call,bind_tc_ok]
  rfl

#print axioms nonempty
#print axioms wrongWrite
end LinkReference.Equivalence.DriverDiagnosedBinder.Controls
