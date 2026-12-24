import LinkDeltaPlanned
import LinkHistoryStores

/-! Two output trees of one project, ours and another linker's. Each link of a tree reads the shared
objects that earlier links left there, and so do the programs when they run. -/
namespace LinkHistoryDynamic
open LinkDelta.Planned (Files)
open LinkObjects.Observed (Kind)

structure Project where
  reference : Files
  native : Files

/-- What the driver reports for a link of this kind, after it has read its inputs. -/
def events (k : Kind) : List String :=
  k.probe ++ (if k.warm then [] else ["prepare ok",if k.success then "finish ok" else "finish err"]) ++
  (if k.success then ["link ok"] ++ (if k.warm then ["cached"] else []) ++
    ["dependencies","reports ok","publish ok","complete ok","commit ok"]
   else ["link err","rollback ok","abandon cold"])

/-- A link that succeeds goes through the dispatcher's steps in this order, and publishes its file last. -/
theorem dispatched {k : Kind} (good : k.success) :
    k.calls.answer = LinkDispatch.policy k.calls.lazyAttempt k.calls.replacement
      k.calls.verdict k.calls.mapResult ∧
    .publish ∈ k.calls.complete ∧ .rollback ∉ k.calls.runtime ∧
      k.calls.commit = [.publish,.ok,.clear,.success] := by
  have done : k.calls.runtime.getLast? = some .success := by
    cases k <;> first | rfl | contradiction
  obtain ⟨linked,noRollback,_,pub,_,commit⟩ := k.calls.success done
  exact ⟨(k.calls.producer linked).1,pub,noRollback,commit⟩

/-- One that fails rolls back. -/
theorem rolled {k : Kind} (bad : k.success = false) : .rollback ∈ k.calls.runtime := by
  cases k <;> first | contradiction | decide

end LinkHistoryDynamic
