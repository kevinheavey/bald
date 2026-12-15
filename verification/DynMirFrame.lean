import DynMirDecode

/-! Locals of the loader loop and its predicate. Read-only borrows
carry their value. Unique borrows point at the local they update. -/
namespace Relr.Dynamic.MirExec
open Rust

inductive Value where
  | dead | unit
  | size (n : Nat)
  | ids (xs : List Nat)
  | used (lookup : Nat → Bool)
  | addr (reg : Nat)
  | cursor (start stop : Nat)
  | choice (v : Option Nat)
  | flag (v : Bool)
  | closure (ids : List Nat) (key : Nat)

abbrev Frame := Nat → Value
abbrev Predicate := List Nat → Nat → Nat → Option Bool

def set (f : Frame) (dst : Nat) (v : Value) : Frame :=
  fun j => if j == dst then v else f j

def getSize : Value → Option Nat
  | .size n => some n
  | .ids xs => some xs.length
  | _ => none

def copy (f : Frame) (dst src : Nat) : Option Frame :=
  match f src with
  | .dead => none
  | v => some (set f dst v)

def take (f : Frame) (dst src : Nat) : Option Frame := do
  return set (← copy f dst src) src .dead

def any (pred : Nat → Option Bool) : List Nat → Option Bool
  | [] => some false
  | a::as => do if ← pred a then return true else any pred as

def stmt (invoke : Predicate) (f : Frame) : Statement → Option Frame
  | (.empty,[d]) => some (set f d (.ids []))
  | (.meta,[d,x]) => do return set f d (.size (← getSize (f x)))
  | (.takeMeta,[d,x]) => do return set (set f x .dead) d (.size (← getSize (f x)))
  | (.range,[d,x]) => do
    let .size n := f x | none
    return set (set f x .dead) d (.cursor 0 n)
  | (.toRange,[d,x]) | (.transfer,[d,x]) => take f d x
  | (.mutable,[d,x]) => some (set f d (.addr x))
  | (.advance,[d,x]) => do
    let .addr i := f x | none
    let .cursor k n := f i | none
    if k < n then return set (set f i (.cursor (k+1) n)) d (.choice (some k))
    return set f d (.choice none)
  | (.tag,[d,x]) => do
    let .choice v := f x | none
    return set f d (.flag v.isSome)
  | (.unwrap,[d,x]) => do
    let .choice (some j) := f x | none
    return set f d (.size j)
  | (.less,[d,x,y]) => do
    let .size a := f x | none
    let .size b := f y | none
    return set f d (.flag (a < b))
  | (.check,[x,y,_]) => do
    let .flag true := f x | none
    return set (set f x .dead) y .dead
  | (.subscript,[d,x,y]) | (.borrowIndex,[d,x,y]) => do
    let .ids xs := f x | none
    let .size i := f y | none
    return set f d (.size (← xs[i]?))
  | (.narrow,[d,x]) => do
    let .size i := f x | none
    guard (i < 2^32)
    return set f d (.size (i % 2^32))
  | (.shared,[d,x]) | (.iter,[d,x]) | (.read,[d,x]) | (.fake,[d,x]) => copy f d x
  | (.deref,[d,x]) | (.widen,[d,x]) => take f d x
  | (.contains,[d,x,y]) => do
    let .used used := f x | none
    let .size i := f y | none
    return set f d (.flag (used i))
  | (.close,[d,x,y]) => do
    let .ids ids := f x | none
    let .size key := f y | none
    return set (set f y .dead) d (.closure ids key)
  | (.any,[d,x,y]) => do
    let .addr i := f x | none
    let .ids xs := f i | none
    let .closure ids key := f y | none
    let b ← any (invoke ids key) xs
    return set (set (set f x .dead) y .dead) d (.flag b)
  | (.push,[d,x,y]) => do
    let .addr i := f x | none
    let .ids xs := f i | none
    let .size j := f y | none
    return set (set (set f i (.ids (xs ++ [j]))) x .dead) d .unit
  | (.captureSlice,[d,x]) => do
    let .closure ids _ := f x | none
    return set f d (.ids ids)
  | (.captureId,[d,x]) => do
    let .closure _ key := f x | none
    return set f d (.size key)
  | (.equal,[d,x,y]) => do
    let .size i := f x | none
    let .size j := f y | none
    return set (set f x .dead) d (.flag (i == j))
  | _ => none

def applyAll (p : Predicate) : List Statement → Frame → Option Frame
  | [], f => some f
  | s::ss, f => (stmt p f s).bind (applyAll p ss)

def machine (p : Predicate) : Machine (List Statement) Frame where
  apply := applyAll p
  read i f := match f i with
    | .flag b => some b.toNat
    | _ => none

def blank : Frame := fun _ => .dead

def invoke (c : Blocks) (ids : List Nat) (key i : Nat) : Option Bool := do
  let m := machine fun _ _ _ => none
  let f := set (set blank 1 (.closure ids key)) 2 (.size i)
  let .stopped r := steps m c 4 (.pending 0 f) | none
  let .flag b := r 0 | none
  return b

def start (n : Nat) (used : Nat → Bool) (ids : List Nat) :=
  set (set (set blank 1 (.size n)) 2 (.used used)) 3 (.ids ids)

def run (main test : Blocks) (n : Nat) (used : Nat → Bool) (ids : List Nat) :
    Option (List Nat) := do
  let .stopped f := steps (machine (invoke test)) main (3+(12*n+3)) (.pending 0 (start n used ids))
    | none
  let .ids out := f 0 | none
  return out

def execute (text : String) (n : Nat) (used : Nat → Bool) (ids : List Nat) : Option (List Nat) := do
  let main ← readCode text RetainOp.body.signature
  let test ← readCode text PriorOp.body.signature
  run main test n used ids

end Relr.Dynamic.MirExec
