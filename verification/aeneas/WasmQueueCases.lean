import WasmInputQueue

/-! A run of the queue: a member waits, two objects, two members, an object, and a member that is read already. -/
open Aeneas Aeneas.Std Result bald_wasm_input_queue
namespace WasmQueueCases

/-- Reading doubles a number. -/
def twice : Parse Unit Nat Nat Nat Nat Unit where
  parse p e l o m :=
    if h : (o.val ++ e.val.map (2*·)).length ≤ Usize.max ∧ (m.val ++ l.val.map (2*·)).length ≤ Usize.max then
      ok (.Ok (),p,.new _,.new _,.from _ h.1,.from _ h.2) else fail .panic

def vec (l : List Nat) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec Nat := .from l h

/-- Stop at an error. -/
def must {α : Type} (r : Result (core.result.Result Unit Unit × α × Unit)) : Result α := do
  let x ← r
  match x with
  | (.Ok _,q,_) => ok q
  | _ => fail .panic

def link : Result (alloc.vec.Vec Nat × alloc.vec.Vec Nat × alloc.vec.Vec Std.Usize) := do
  let q ← Queue.new Nat Nat Nat Nat
  let q ← Queue.archive q (vec [10])
  let q ← must (Queue.object twice q 0 ())
  let q ← must (Queue.object twice q 1 ())
  let q ← Queue.archive q (vec [11,12])
  let q ← must (Queue.object twice q 2 ())
  let q ← must (Queue.member twice q 7 ())
  let q ← must (Queue.flush twice q ())
  Queue.finish q

/-- The number of objects before each member. -/
def before : Option (List Nat) := match link.match with | .ok (_,_,ps) => some (ps.val.map (·.val)) | _ => none

def QueueEnds := before
def QueueSized := before
def QueueMember := before
end WasmQueueCases
