import Limits

/-! Executable observations of the public API. Compare the bytes of
each rejected spelling, including multiple errors on one input. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.OperandCases

deriving instance BEq for args.Operand

inductive Message where
  | number (field : args.Operand) (bytes : List Nat)
  | page
  | conflict
deriving BEq

inductive View where
  | pass (bytePage : Bool) (heap : Nat) (initial maximum : Option Nat) (fixed : Bool)
  | bad (messages : List Message)
deriving BEq

def message : args.Error → Message
  | .Number k s => .number k ((Slice.val s).map UScalar.val)
  | .PageSize => .page
  | .ConflictingMaximum => .conflict

def descriptor (c : MemoryConfig) : View :=
  let page := match c.page with | .Byte => true | .Standard => false
  let init := c.initial.map (fun n => n.inner.val.val)
  match c.maximum with
  | .Automatic => .pass page c.heap.val init none false
  | .Fixed => .pass page c.heap.val init none true
  | .Bytes n => .pass page c.heap.val init (some n.inner.val.val) false

def resolve (edits : List (args.Operand × Str)) (fixed : Bool := false) : Option View :=
  let test : Result View := do
    let start ← fresh
    let r ← if fixed then args.Requests.fix_maximum start else ok start
    let req ← edits.foldlM (fun state (kv : args.Operand × Str) => args.Requests.set state kv.1 kv.2) r
    let result ← query req
    match result with
    | .Ok c => ok (descriptor c)
    | .Err e => ok (.bad (e.val.map message))
  match test.match with
  | .ok v => some v
  | _ => none

def ArgSet := resolve [(.InitialHeap, toStr "x"), (.InitialHeap, toStr "9")]
def ArgFixed := resolve [] true
def ArgPlus := resolve [(.InitialHeap, toStr "+1")]
def ArgSigned := resolve [(.InitialHeap, toStr "-1")]
def ArgBad := resolve [(.InitialHeap, toStr "x")]
def ArgPage := resolve []
def ArgZero := resolve [(.MaxMemory, toStr "-0")] true
def ArgConflict := resolve [(.MaxMemory, toStr "2")] true
def ArgOrder := resolve [(.InitialMemory, toStr "i"), (.MaxMemory, toStr "m")]
def ArgSecondary := resolve [(.PageSize, toStr "x")]
def ArgEcho := resolve [(.InitialHeap, toStr "2"), (.PageSize, toStr "?")]

end Wasm.OperandCases
open Wasm.OperandCases
