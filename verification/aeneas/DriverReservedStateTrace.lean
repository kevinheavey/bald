import Control_bald_elf_reserved_symbols

/-! Normal ULLBC of dynamic::bind. Generate on the pinned fork with
-lean-control -control-function bind=bald_elf_reserved_symbols::dynamic::bind
-control-data bind -control-function 'machine=bind::{impl * for *::{closure}*}::call_once'
-control-data machine. We only interpret the operations before lookup_gidx.
Unknown tests, calls, projections, writes through pointers and non-write
operations fail the projection. No summary is supplied for bind. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_elf_reserved_symbols
namespace LinkReference.Equivalence.DriverReservedState
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Read the complete closure, including both dereferences of its argument,
the field, constant, operator and destination. -/
def predicate (machine arm : Nat) : Option Bool := do
  let some block ← fn_machine[0]? | none
  let .ret := block.exit | none
  let [.assign .., .assign .., .assign ..] := block.ops | none
  let [⟨"_3", .use (.move "_2.0" .other)⟩,
       ⟨"_4", .use (.copy "(*(*_3)).e_machine" .u16)⟩,
       ⟨"_0", .binary op (.move "_4" .u16) (.read "bald_elf_types::EM_AARCH64" .u16)⟩]
      ← data_fn_machine.row? 0 | none
  match op with
  | .ne => some (machine != arm)
  | .eq => some (machine == arm)
  | _ => none

/-- Locals on the normal path, keeping the mutable argument intact as
one value. Only the machine projection of a shared file is demanded. -/
inductive Value (R : Type) where
  | state (r : R)
  | files (machines : List Nat)
  | first (machine : Option Nat)
  | flag (b : Bool)
  | closure | unit | success

abbrev Locals (R : Type) := List (String × Value R)
variable {R : Type}

private def rhs (arm : Nat) (env : Locals R) : Rhs → Option (Value R)
  | .use (.copy x .bool) => env.lookup x
  | .other "&(*_2) with_metadata(read _2.metadata)" => env.lookup "_2"
  | .call "core::slice::{[T]}::first" [.move x .other] => do
    let .files fs ← env.lookup x | none
    return .first fs.head?
  | .construct "bald_elf_reserved_symbols::dynamic::bind::{closure}<'275, '276, '277, '278, '279, '280, '281, '282>" none [] =>
    some .closure
  | .call "core::option::{core::option::Option<T>}::is_none_or"
      [.move x .other, .move y .other] => do
    let .closure ← env.lookup y | none
    let .first f ← env.lookup x | none
    match f with
    | none => some (.flag true)
    | some m => return .flag (← predicate m arm)
  | .construct "()" none [] => some .unit
  | .construct "core::result::Result<(), anyhow::Error>" (some 0) [.move x .other] => do
    let .unit ← env.lookup x | none
    return .success
  | _ => none

private def store (arm : Nat) (env : Locals R) (w : Write) : Option (Locals R) := do
  guard (["_0", "_7", "_8", "_9", "_10", "_11", "_12"].contains w.place)
  return (w.place, ← rhs arm env w.value) :: env

private def writesOnly : Op → Bool
  | .assign .. | .call .. => true
  | _ => false

private def nextPc (env : Locals R) : Exit → Option Nat
  | .jump n => some n
  | .switch (.value test) arms other => do
    let x ← match test with
      | "move _7" => some "_7"
      | "move _8" => some "_8"
      | _ => none
    let .flag b ← env.lookup x | none
    (arms.lookup (toString b)).or other
  | _ => none

inductive Outcome (R : Type) where
  | ok (r : R)
  | lookup

/-- Read the actual block, including all writes, before following its
successor. Stop at the first lookup without interpreting it. -/
def runBind (arm : Nat) : Nat → Nat → Locals R → Option (Outcome R)
  | 0, _, _ => none
  | fuel+1, pc, env => do
    let some b ← fn_bind[pc]? | none
    let row ← data_fn_bind.row? pc
    guard (b.ops.all writesOnly && b.ops.length == row.length)
    if let some ⟨_, .call "bald_resolve_types::lookup_gidx" _⟩ := row.getLast? then
      return .lookup
    let env ← row.foldlM (store arm) env
    if let .ret := b.exit then
      let .success ← env.lookup "_0" | none
      let .state r ← env.lookup "_1" | none
      return .ok r
    runBind arm fuel (← nextPc env b.exit) env

def bindTrace (r : R) (files : List Nat) (arm : Nat) (relocatable : Bool) :=
  runBind arm 7 0 [("_1", .state r), ("_2", .files files), ("_6", .flag relocatable)]

theorem x86_trace (r : R) (tail : List Nat) (relocatable : Bool) :
    bindTrace r (62 :: tail) 183 relocatable = some (.ok r) := by
  cases relocatable <;> rfl

theorem arm_trace (r : R) (tail : List Nat) :
    bindTrace r (183 :: tail) 183 false = some .lookup := by
  rfl

#print axioms x86_trace
#print axioms arm_trace
end LinkReference.Equivalence.DriverReservedState
