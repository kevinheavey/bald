import DriverJobJoin

namespace DriverJobJoin.Examples
open LinkRoutes DriverThreads

private def content : Content := ⟨[(0,1), (0,2)], [(1,3)]⟩
private def writers : List Stores :=
  [content.inputs ++ content.notes, [], [(2,4)], [(3,5)], [(4,6)]]

private def events : List Event :=
  [(0,some (0,1)), (4,some (4,6)), (1,none), (2,some (2,4)), (4,none),
   (0,some (0,2)), (3,some (3,5)), (2,none), (3,none), (0,some (1,3)), (0,none)]

private theorem accepted : joined (jobs writers) events = true := by decide

example : indices events = [0,4,2,0,3,0] := by decide
example : history 1 events = [none] :=
  completion accepted (w := []) rfl
example : Mixed writers (stores events) := DriverJobJoin.mixed accepted
example : trace ((indices events).map (·, 1)) writers = stores events :=
  replay_indices accepted
example : (visible (zeros 5) events).data = #[2,3,4,5,6] := by decide

example (b : ByteArray) :
    visible b events =
      write (write (write (write (write b content.inputs) [(2,4)]) content.notes) [(3,5)]) [(4,6)] :=
  static_file content [(2,4)] [(3,5)] [(4,6)] b accepted (by
    simp [Apart, content]
    grind)

-- Every store is visible but the last completion is missing.
example : joined (jobs writers) events.dropLast = false := by decide
example : joined (jobs writers) ((0,none) :: events) = false := by decide
example : joined (jobs writers) (events ++ [(1,none)]) = false := by decide
example : joined (jobs writers) ((5,none) :: events) = false := by decide
example : joined (jobs writers) ((0,some (0,2)) :: events.tail) = false := by decide

-- Equal payloads cannot lend each other an index or a completion.
private def twins : Queue := jobs [[(0,1)], [(0,1)]]
example : joined twins [(1,some (0,1)), (1,none), (0,some (0,1)), (0,none)] = true := by decide
example : joined twins [(1,some (0,1)), (1,none), (1,some (0,1)), (0,none)] = false := by decide

end DriverJobJoin.Examples
