import DriverWriterSchedule
import DriverExtentExamples

namespace LinkReference.Equivalence.DriverWriterSchedule.Controls
open LinkRoutes DriverProductionObserve DriverEmptyDynamic DriverWriters DriverWriterInstall
open DriverExtent.Examples DriverAppliedJobs

private def dir : DriverTablesReturn.Directory := ⟨4,⟨#[65]⟩,6,⟨#[66]⟩⟩
private def input : Input Nat :=
  ⟨4,[(1,⟨#[11,12]⟩),(2,⟨#[22]⟩)],.ok dir,13,DriverHeaderReturn.copy 17 ⟨[99],[]⟩⟩
private def writer : Calls types.types := {calls (some 7) with
  contents := fun _ _ _ _ _ => some ⟨stores input.pieces,[]⟩
  tables := fun _ _ _ _ _ => DriverTablesReturn.trace input.directory
  headers := fun _ _ _ _ _ => some [(0,99)]}
private def jobs : Writers writer () [] () () () :=
  ⟨7,⟨stores input.pieces,[]⟩,[],[],stores dir.pieces,[(0,99)],rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ordered : queue jobs = pending input.pieces dir [99] ∧ LinkRoutes.Apart (queue jobs) := by
  refine queues jobs input dir [99] (by decide) ?_ rfl ⟨by decide,by decide,by decide⟩ rfl rfl rfl rfl rfl
  intro q mem
  simp only [input,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> decide

private def observe (ws : List Stores) (ts : List Nat) :=
  (applyJobs ws (zeros 7) (ts.map some)).map (·.2.data)

private def ticks := [3,0,4,0,3,0,1,2,3,0,3,4]
#guard observe (queue jobs) ticks == some #[99,11,22,0,65,0,66]
#guard observe (pending input.pieces.reverse dir [99]) ticks == some #[99,11,12,0,65,0,66]

-- Omitting the overwritten store preserves the image but changes the
-- queue and the number of ticks needed to retire worker zero.
private def short := pending [(1,⟨#[11,22]⟩)] dir [99]
#guard observe short [3,0,4,0,3,1,2,3,0,3,4] == observe (queue jobs) ticks
#guard observe short ticks == none
example : short ≠ queue jobs := by decide

-- Even an equal-valued store in the header prefix breaks separation.
private def clash := pending ((0,⟨#[99]⟩) :: input.pieces) dir [99]
#guard observe clash (0 :: ticks) == observe (queue jobs) ticks

theorem rejected : ¬ LinkRoutes.Apart clash := by
  intro free
  have ne := (List.pairwise_cons.mp free).1 [(0,99)] (by simp [DriverWriters.emit])
    (0,99) List.mem_cons_self (0,99) List.mem_cons_self
  exact ne rfl

#print axioms ordered
#print axioms rejected
end LinkReference.Equivalence.DriverWriterSchedule.Controls
