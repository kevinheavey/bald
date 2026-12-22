import LinkWorkerEager

/-! Build the same context from the collector's completed columns.
The caller chooses a run size and any permutation of the resulting
iterations. The fresh static projection has an empty swept bitmap. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining
open _root_.Slots _root_.Slots.bald_input_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def fromWorkers (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (ps : List NamePart) (fs : Slice InputFile) (res : NativeTable)
    (b : Slots.Base) (place : Placements) (requested : Std.Usize)
    (initial : Slice Std.U64) (schedule : List Worker.Iteration) : Result FileSymbolContext := do
  let names ← readNames ps
  if names.length ≠ res.globals.slice.val.length then fail .panic
  else
    let output ← Worker.collect requested [] (applyGlobal mode r j l names)
      res.globals.slice.val initial.val schedule
    let actual ← asSlice output.globals
    let gs ← bindings actual
    let vs ← asSlice output.values
    ok (install b place fs res gs vs)

def Concurrent (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (ps : List NamePart) (fs : Slice InputFile) (res : NativeTable)
    (b : Slots.Base) (place : Placements) (c : FileSymbolContext) :=
  ∀ requested (initial : Slice Std.U64), res.globals.val.length ≤ initial.val.length →
    let todo := Worker.tasks (Worker.config requested).width res.globals.val.length
    ∀ schedule, schedule.Perm todo →
      fromWorkers mode r j l ps fs res b place requested initial schedule = ok c

variable {r : Request} {j : Job} {l : Layout} {ps : List NamePart}
    {fs : Slice InputFile} {res : NativeTable} {place : Placements} {mode : GlobalValue.Mode}
    {b : Slots.Base} {c : FileSymbolContext} {names : List Binding.Bytes}

theorem parallel_context (read : readNames ps = ok names) (len : names.length = res.globals.val.length)
    (run : fromResolution mode r j l ps fs res b place = ok c) :
    Concurrent mode r j l ps fs res b place c := by
  intro requested initial space todo schedule order
  have actual : asSlice res.globals.slice.val = ok res.globals.slice := by
    rw [asSlice,dite_eq_left res.globals.slice.property]
    exact congrArg ok (Slice.ext _ _ (Slice.from_val ..))
  have outputs := parallel (gs := res.globals.slice) mode r j l requested len space order
  have same : names.length = res.globals.slice.val.length := len
  simp only [fromResolution,read,bind_ok,same,ne_eq,not_true_eq_false,ite_false] at run
  simp only [fromWorkers,read,bind_ok,same,ne_eq,not_true_eq_false,ite_false,outputs,columns,actual]
  exact run

end LinkReference.Eager
