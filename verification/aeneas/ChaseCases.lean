import GcClosure

/-! One section leads to a hundred, which lead to nothing. -/
open Aeneas Aeneas.Std Result bald_gc_closure
open bald_input_types (InputSectionId)
namespace ChaseCases

private abbrev Log := List Nat

private def find (log : Log) (batch : Slice InputSectionId) : alloc.vec.Vec InputSectionId × Log :=
  (.from (if log.isEmpty then List.replicate 100 ⟨0#u32,0#u32⟩ else [])
    (by split <;> simp; scalar_tac),log ++ [batch.val.length])

private def expand : core.ops.function.FnMut Log (Slice InputSectionId × alloc.vec.Vec InputSectionId)
    (alloc.vec.Vec InputSectionId) where
  FnOnceInst := { call_once := fun log args => ok (find log args.1).1 }
  call_mut := fun log args => ok (find log args.1)

private def spawn : core.ops.function.FnMut Log (alloc.vec.Vec InputSectionId) Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut := fun log batch => ok ((),log ++ [batch.val.length])

/-- The lengths of the expanded and of the spawned batches. -/
def BatchLengths : Option (Log × Log) :=
  match (chase expand spawn (.from [⟨0#u32,0#u32⟩] (by simp; scalar_tac)) [] []).match with
  | .ok out => some out
  | _ => none

end ChaseCases
