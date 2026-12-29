import DriverProductionOutcomeControl
import DriverProductionOutcomeIO
import Control_bald_native_runtime

/-! Native runtime after the backend has written. The boundaries are
the handoff of CommittedOutputs and the return of a categorized error.
The runtime itself chooses whether to commit or roll back. -/
namespace DriverProductionOutcome.Runtime
open Control_bald_native_runtime Aeneas.Control

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The same transaction is borrowed for completion and consumed by
commit, or passed with the error to rollback. _1._31 is named_output. -/
theorem sites :
    (ops fn_runtime 463).drop 2 =
      [.assign "_664" "&_574", .assign "_663" "&(*_664)", .assign "_666" "&_1._3",
       .assign "_665" "&(*_666)", .assign "_670" "&_1._31", .assign "_669" "&(*_670)",
       .call "_668" "std::path::{impl core::ops::deref::Deref<std::path::Path> for std::path::PathBuf}::deref<'10759>(move _669)"] ∧
    (ops fn_runtime 464).head? = some (.assign "_667" "&(*_668) with_metadata(read _668.metadata)") ∧
    (ops fn_runtime 469).getLast? = some (.call "_657"
      "bald_link_outcome::complete_link<'10868, '10869, '10870, '10871, '10872, '10873, '10874, '10875, '10876, '10877>(move _658, move _659, move _661, move _663, move _665, move _667, move _671, move _681, move _685, move _688, move _689, move _690)") ∧
    testAt fn_runtime 472 = some (.variant "_657") ∧
    (ops fn_runtime 473).drop 1 = [.assign "_697" "move _574", .assign "_698" "&(*_1._28)",
      .call "_696" "bald_output_io::{bald_output_io::OutputTransaction}::commit<'10931>(move _697, move _698)"] ∧
    (ops fn_runtime 488)[2]? = some (.assign "_704" "move _574") ∧
    testAt fn_runtime 493 = some (.variant "_693") ∧
    (ops fn_runtime 675).getLast? = some (.call "_711" "bald_link_outcome::rollback_output_reporting(move _712, move _713)") ∧
    ops fn_runtime 677 = [.call "_714" "bald_link_outcome::disown_failed_commit<'11494>(move _715)"] ∧
    (ops fn_runtime 679).head? = some (.assign "_0" "core::result::Result::Err { _0: move _717 }") :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Action where
  | complete | commit | accepted | rollback | disown | failed
  deriving DecidableEq, Repr

private def arm (ok : Bool) : Choice :=
  .arm (if ok then "core::result::Result::Ok" else "core::result::Result::Err")

def view (completed committed : Bool) : View Action where
  entry := 463
  stop pc := pc == 494 || pc == 679
  emit pc _ := match pc with
    | 469 => [.complete]
    | 473 => [.commit]
    | 494 => [.accepted]
    | 675 => [.rollback]
    | 677 => [.disown]
    | 679 => [.failed]
    | _ => []
  onEdge pc edge :=
    let expected := match pc with
      | 472 => arm completed
      | 493 => arm (completed && committed)
      | _ => .jump
    if edge == expected then some [] else none

def actions (completed committed : Bool) : List Action :=
  [.complete] ++ (if completed then [.commit] else []) ++
    if completed && committed then [.accepted] else [.rollback,.disown,.failed]

theorem paths (completed committed : Bool) :
    traces fn_runtime (view completed committed) 32 = some [actions completed committed] := by
  cases completed <;> cases committed <;> decide +kernel

theorem exactPath (completed committed : Bool) (w : List Action) :
    Returns fn_runtime (view completed committed) w ↔ w = actions completed committed := by
  rw [traces_exact (paths completed committed),List.mem_singleton]

def accepted (completed : Bool) : Option Bool := do
  let committed ← if completed then Transaction.commit else some false
  let [w] ← traces fn_runtime (view completed committed) 32 | none
  return w.getLast? == some .accepted

theorem accepted_eq (completed : Bool) : accepted completed = some completed := by
  cases completed <;> simp [accepted,Transaction.commit_eq,paths,actions]

#print axioms sites
#print axioms paths
#print axioms exactPath
#print axioms accepted_eq
end DriverProductionOutcome.Runtime
