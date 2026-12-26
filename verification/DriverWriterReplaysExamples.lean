import DriverWriterReplays
import DriverWritersExamples

namespace DriverWriterReplays.Examples
open LinkRoutes DriverFreshZeros DriverJobJoin
open DriverWriters.Examples (plan content exampleFacts)

private def writers : List Stores :=
  [content.inputs ++ content.notes, [], [(80,2)], [(104,3)], [(0,0x7f)]]

-- Job zero overwrites its own byte and emits notes before unwind.
private def events : List Event :=
  [(0,some (64,0)), (4,some (0,0x7f)), (0,some (64,0x90)), (1,none),
   (0,some (96,7)), (0,some (88,4)), (0,none), (3,some (104,3)),
   (2,some (80,2)), (4,none), (2,none), (3,none)]

private theorem mapOk : mapped 128 112 [0,0,127] = some (zeros 112) :=
  mapped_eq (by decide) (by simp)

private theorem joinOk : joined (jobs writers) events = true := by decide

theorem run : Execution 112 writers events (zeros 112) := execute mapOk joinOk

private theorem facts : (plan 80).Facts
    (DriverWriters.groups content [] [(80,2)] [(104,3)] [(0,0x7f)]) where
  checked := exampleFacts.checked
  fits := by
    intro g
    have bound := exampleFacts.fits g
    cases g <;> first | exact bound | simp [DriverWriters.groups]
  contents := exampleFacts.contents
  dynamic := by apply DriverWriters.preserves_of_mem; simp [DriverWriters.groups]
  unwind := exampleFacts.unwind
  leaves := exampleFacts.leaves
  notes := exampleFacts.notes
  symbols := exampleFacts.symbols
  elf := exampleFacts.elf

theorem file : Replay 112 [content.inputs,[],[(80,2)],content.notes,[(104,3)],[(0,0x7f)]]
    (zeros 112) (visible (zeros 112) events) :=
  stages mapOk joinOk facts

example : (DriverThreads.chunks (dispatch events) 112 writers).extract 65 80 = zeros 15 := by
  rw [run.scheduled]
  exact file.holes 65 15 (by decide) (by simp [Gap,content] <;> grind)

set_option maxRecDepth 4096 in
example : (visible (zeros 112) events).data[64]? = some 0x90 := by decide
example : mapped 111 112 [] = none := by decide
example : mapped 128 112 [128] = none := by decide
example : stores events.dropLast = stores events := by decide
example : joined (jobs writers) events.dropLast = false := by decide

-- A successful barrier alone cannot give stage order.
private def race : List Stores := [[(0,1)],[(0,2)]]
private def reversed : List Event := [(1,some (0,2)),(1,none),(0,some (0,1)),(0,none)]

example : Execution 1 race reversed (zeros 1) :=
  execute (mapped_eq (capacity := 1) (touches := []) (by decide) (by simp)) (by decide)
example : ¬ Apart race := by simp [Apart,race]
example : (visible (zeros 1) reversed).data ≠ (race.foldl write (zeros 1)).data := by decide

#print axioms run
#print axioms file
end DriverWriterReplays.Examples
