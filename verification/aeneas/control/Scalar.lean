import Operands

/-! Interpret selected straight-line writes in an Aeneas table as arithmetic
on natural numbers. This is a projection on successful scalar operations.
Callers supply the live inputs and justify range and nonzero assumptions.
Only lossless casts are accepted. The target here is x86-64. -/
open Aeneas.Control.Data

namespace Observe.Math

abbrev Env := List (String × Nat)

def width : Scalar → Option Nat
  | .u8 => some 8
  | .u16 => some 16
  | .u32 => some 32
  | .u64 | .usize => some 64
  | .u128 => some 128
  | _ => none

def arg (e : Env) : Arg → Option (Scalar × Nat)
  | .read p t => (e.lookup p).map (t, ·)
  | a => argValue e a

def binary (op : Bin) (x y : Nat) : Option Nat :=
  match op with
  | .and => some (x &&& y)
  | .or => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .add .panic => some (x + y)
  | .sub .panic => some (x - y)
  | .mul .panic => some (x * y)
  | .div .panic => some (x / y)
  | .rem .panic => some (x % y)
  | .shl .panic => some (x <<< y)
  | .shr .panic => some (x >>> y)
  | _ => none

def value (e : Env) : Rhs → Option Nat
  | .use a => do
    let (t,x) ← arg e a
    let _ ← width t
    return x
  | .not a => do
    let (t,x) ← arg e a
    return 2^(← width t) - 1 - x
  | .cast ty a => do
    let (t,x) ← arg e a
    guard ((← width t) ≤ (← width ty))
    return x
  | .binary op a b => do
    let (t,x) ← arg e a
    let (u,y) ← arg e b
    let _ ← width t
    let _ ← width u
    binary op x y
  | _ => none

/-- Read in dependency order. Reject missing, ambiguous or unmodeled writes. -/
def run (t : Table) (e : Env) (sites : List (Nat × List String)) : Option Env := do
  let mut state := e
  for (pc, places) in sites do
    for p in places do
      let v ← value state (← at? t pc p)
      state := (p, v) :: state
  return state

end Observe.Math
