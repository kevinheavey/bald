import LinkWorkerPolicy

/-! Invoke the paired assignment workers with the calculated policy
and the cardinality of the very globals they will process. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining
open _root_.Slots _root_.Slots.bald_input_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def fromCaller (e : Worker.Recording) (seed : GlobalValue.Base) (r : Request) (j : Job)
    (l : Layout) (ps : List NamePart) (fs : Slice InputFile) (res : NativeTable)
    (b : Slots.Base) (place : Placements) (threads : Std.Usize)
    (initial : Slice Std.U64) (schedule : List Worker.Iteration) : Result FileSymbolContext := do
  let (mode,requested) ← Worker.launch e seed r res.globals.val.length threads
  fromWorkers mode r j l ps fs res b place requested initial schedule

def Invoked (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (ps : List NamePart) (fs : Slice InputFile) (res : NativeTable)
    (b : Slots.Base) (place : Placements) (c : FileSymbolContext) :=
  ∀ e : Worker.Recording, ∀ seed, e.mode seed r j = mode →
    ∀ threads : Std.Usize, 0 < threads.val →
      Worker.launch e seed r res.globals.val.length threads = ok (mode,1#usize) ∧
      ∀ initial : Slice Std.U64, res.globals.val.length ≤ initial.val.length →
        ∀ schedule, schedule.Perm (Worker.tasks 1024 res.globals.val.length) →
          fromCaller e seed r j l ps fs res b place threads initial schedule = ok c

variable {r : Request} {j : Job} {l : Layout} {ps : List NamePart}
    {fs : Slice InputFile} {res : NativeTable} {place : Placements} {mode : GlobalValue.Mode}
    {b : Slots.Base} {c : FileSymbolContext}

theorem Concurrent.invoked (h : Concurrent mode r j l ps fs res b place c)
    (count : res.globals.val.length = (spellings r j).dedup.length) :
    Invoked mode r j l ps fs res b place c := by
  intro e seed selected threads live
  have run := Worker.launched e seed r j count live
  rw [selected] at run
  refine ⟨run,?_⟩
  intro initial space schedule order
  rw [fromCaller,run,bind_ok]
  exact h 1#usize initial space schedule order

end LinkReference.Eager
