import DynPltArchRust
import ElfExpr
import Decision

/-! Evaluate instruction fields along selected successful writer paths.
The caller provides live inputs at the first selected block. Memory, loop
iterations, and architecture dispatch are checked separately. -/
open Aeneas.Control.Data Observe Observe.Math ElfExpr
namespace PltFields

/-- The PowerPC helper calls use the contracts checked by DynPltPower.
Logical right shifts here have unsigned input and a literal shift count. -/
private def fieldValue (e : Env) : Rhs → Option Nat
  | .binary (.shr .panic) a (.int .i32 (.ofNat n)) => do
    let (ty,v) ← arg e a
    guard (n < (← width ty))
    return v >>> n
  | .call "bald_elf_ppc32::ha" [a] | .call "bald_elf_ppc64::ha" [a] =>
    do return ((← operand e a) + 32768) / 65536 % 65536
  | .call "bald_elf_ppc32::lo" [a] | .call "bald_elf_ppc64::lo" [a] =>
    do return (← operand e a) % 65536
  | .call "core::convert::num::{impl core::convert::From<u16> for u32}::from" [a] =>
    operand e a
  | .cast .u32 (.move p .usize) => (e.lookup p).map (· % 2^32)
  | rhs => evaluate e rhs

def run := traceWith fieldValue

def wordsAt (t : Table) (e : Env) (path : Trace) (out : List Nat) : Option (List Int) := do
  let state ← run t e path
  out.mapM fun i => (state.lookup (reg i)).map Int.ofNat

def literals (t : Table) (place : String) (ty : Scalar) : Option (List Int) := do
  let some (.array xs) := at? t 0 place | none
  xs.mapM fun
    | .int u n => if ty == u then some n else none
    | _ => none

def literal (t : Table) (pc : Nat) (place : String) (ty : Scalar) : Option Nat := do
  let some (.use (.int u (.ofNat n))) := at? t pc place | none
  guard (ty == u)
  return n

def splice (t : Table) (place : String) (ty : Scalar) (index : Nat) (v : Int) : IO Table := do
  let some (.array xs) := at? t 0 place | throw (IO.userError "missing instruction array")
  change t (0,place,.array (xs.set index (.int ty v)))

def checkMutation (name : String) (before after : Bool) : IO Unit := do
  unless before && !after do throw (IO.userError s!"instruction control failed for {name}")

/-- Include carries, negative deltas and wraparound. -/
def addresses : List (Nat × Nat) := [(0,0), (0x8000,0x7fff), (0x1000,0x1800),
  (0x1234,0x923c), (0,0xfffffff8), (0xfffffff8,8), (0x1000,0x100001000),
  (0x4000,0xfffffffffffffff8)]

end PltFields
