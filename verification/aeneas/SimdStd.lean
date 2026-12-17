module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Simd

/-- Rust Iterator::position, including predicate state and the remaining iterator.
The checked increment cannot overflow when scanning a slice. -/
def positionStep {I P T : Type} (it : core.iter.traits.iterator.Iterator I T)
    (pred : core.ops.function.FnMut P T Bool) (state : I × P × Std.Usize) :
    Result (ControlFlow (I × P × Std.Usize) (Option Std.Usize × I)) := do
  let (iter, f, i) := state
  let (x, iter') ← it.next iter
  match x with
  | none => ok (done (none, iter'))
  | some a =>
    let (hit, f') ← pred.call_mut f a
    if hit then ok (done (some i, iter'))
    else
      let j ← i + 1#usize
      ok (cont (iter', f', j))

end Simd
