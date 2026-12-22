import LinkResolverWorker
import LinkWorkerCaller

/-! Run the compiled caller policy and install the worker columns in
the eager context. COMMON setup precedes the paired worker loop. The
same names, resolution, placements and files serve every schedule. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining
open LinkReference.Eager (InputFile Placements)
open _root_.Slots _root_.Slots.bald_input_types
namespace LinkReference.Resolver
set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

def fromCaller (e : Worker.Recording) (seed : GlobalValue.Base) (r : Request) (j : Job)
    (l : Layout) (ps : List NamePart) (fs : Slice InputFile) (res : NativeTable)
    (b : Slots.Base) (place : Placements) (threads : Std.Usize)
    (prior : Slice Std.U64) (schedule : List Worker.Iteration) : Result FileSymbolContext := do
  let plan ← Worker.launch e seed r res.globals.val.length threads
  let names ← readNames ps
  if names.length ≠ res.globals.slice.val.length then fail .panic
  else
    let output ← (do
      let vs ← setup j l names res.globals.slice.val prior.val
      Worker.collect plan.2 [] (callback plan.1 r j l (!e.strip) names)
        res.globals.slice.val vs schedule)
    let actual ← asSlice output.globals
    let gs ← Eager.bindings actual
    let vs ← asSlice output.values
    ok (Eager.install b place fs res gs vs)

def Invoked (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (ps : List NamePart) (fs : Slice InputFile) (res : NativeTable)
    (b : Slots.Base) (place : Placements) (c : FileSymbolContext) :=
  ∀ e : Worker.Recording, ∀ seed, e.mode seed r j = mode →
    ∀ threads : Std.Usize, 0 < threads.val →
      ∀ prior : Slice Std.U64, res.globals.val.length ≤ prior.val.length →
        ∀ schedule, schedule.Perm (Worker.tasks 1024 res.globals.val.length) →
          fromCaller e seed r j l ps fs res b place threads prior schedule = ok c

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {ps : List NamePart}
    {fs : Slice InputFile} {res : NativeTable} {place : Placements} {mode : GlobalValue.Mode}
    {b : Slots.Base} {c : FileSymbolContext} {strict : Bool} {addr : NameAddress} {total : Std.U32}

theorem invoked (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : FitsFiles j) (bound : Resolved strict r j addr ps total res.globals.slice)
    (read : readNames ps = ok (joinedNames ps)) (len : (joinedNames ps).length = res.globals.val.length)
    (count : res.globals.val.length = (spellings r j).dedup.length)
    (run : Eager.fromResolution mode r j l ps fs res b place = ok c) :
    Invoked mode r j l ps fs res b place c := by
  intro e seed selected threads pos prior room schedule order
  have launch := Worker.launched e seed r j count pos
  rw [selected] at launch
  have result := parallel (prior := prior.val) (schedule := schedule) mode (!e.strip) 1#usize
    ready image host fits bound len room order
  have actual : asSlice res.globals.slice.val = ok res.globals.slice := by
    rw [asSlice,dite_eq_left res.globals.slice.property]
    exact congrArg ok (Slice.ext _ _ (Slice.from_val ..))
  have same : (joinedNames ps).length = res.globals.slice.val.length := len
  simp only [Eager.fromResolution,read,bind_ok,same,ne_eq,not_true_eq_false,ite_false] at run
  simp only [fromCaller,launch,read,bind_ok,same,ne_eq,not_true_eq_false,ite_false,result,Eager.columns,actual]
  exact run

end LinkReference.Resolver
