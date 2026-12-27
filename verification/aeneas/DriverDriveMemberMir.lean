import Control_bald_ppc64_save_restore

/-! A partial interpreter of the direct-object path. Read the normal
successors and typed operands from ULLBC. A failed observation is distinct
from both find_map returning None and the Rust result Ok(()). -/
namespace LinkReference.Equivalence.DriverDriveMember
open Aeneas.Control Aeneas.Control.Data Control_bald_ppc64_save_restore

namespace Mir
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Code where
  graph : Program
  writes : Table

def callback : Code := ⟨fn_pick,data_fn_pick⟩
def append : Code := ⟨fn_member,data_fn_member⟩

/-- Require exactly these writes in order. Reject assertions, drops,
and any operation outside the assignment and call fragment. -/
def read (c : Code) (pc : Nat) (row : List Write) : Option Exit := do
  let block ← c.graph[pc]?.join
  guard (block.ops.all fun
    | .assign .. | .call .. => true
    | _ => false)
  guard (block.ops.length = row.length)
  guard (c.writes.row? pc = some row)
  return block.exit

def jump (e : Exit) : Option Nat :=
  e.edges.lookup .jump

def select (e : Exit) (test : Test) (arm : String) : Option Nat := do
  let .switch t cases other := e | none
  guard (test = t)
  cases.lookup arm <|> other

abbrev Fields := Nat × Bool

/-- Interpret the FnMut argument as RawInput::Object. The two scalar
copies, tuple indices and Some discriminant must match the emitted writes. -/
def pick (c : Code) (x : Fields) : Option (Option Fields) := do
  let entry ← read c 0 [⟨"_3",.use (.move "_2.0" .other)⟩]
  let pc ← select entry (.variant "(*_3)") "bald_input_types::RawInput::Object"
  let next ← read c pc [
    ⟨"_4",.other "&((*_3) as variant bald_input_types::RawInput::Object)._0"⟩,
    ⟨"_6",.use (.copy "(*(*_4)).e_machine" .u16)⟩,
    ⟨"_7",.use (.copy "(*(*_4)).big_endian" .bool)⟩,
    ⟨"_5",.construct "()<u16, bool>" none [.move "_6" .u16,.move "_7" .bool]⟩,
    ⟨"_0",.construct "core::option::Option<(u16, bool)>" (some 1) [.move "_5" .other]⟩]
  let done ← jump next
  guard (read c done [] = some .ret)
  return some (x.1,x.2)

/-- Borrow argument 3 shared, dereference the vector, take its slice
iterator and call find_map with the first closure, leaving _4 live. -/
def borrow (c : Code) : Option Nat := do
  let a ← read c 0 [
    ⟨"_9",.other "&(*_3)"⟩,
    ⟨"_8",.call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
      [.move "_9" .other]⟩]
  let b ← read c (← jump a) [
    ⟨"_7",.other "&(*_8) with_metadata(read _8.metadata)"⟩,
    ⟨"_6",.call "core::slice::{[T]}::iter" [.move "_7" .other]⟩]
  let d ← read c (← jump b) [
    ⟨"_5",.other "&two-phase-mut _6"⟩,
    ⟨"_10",.construct "bald_ppc64_save_restore::append_member::{closure}<'117, '118, '119, '120, '121>" none []⟩,
    ⟨"_4",.call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::find_map"
      [.move "_5" .other,.move "_10" .other]⟩]
  jump d

/-- Standard slice iteration in input order. Failure to interpret a
callback stops the execution instead of skipping the element. -/
def first {α : Type} (c : Code) (project : α → Fields) (xs : List α) :=
  xs.findSomeM? (m := Option) (fun x => pick c (project x))

def branch (c : Code) (pc : Nat) (v : Option Fields) : Option Nat := do
  let e ← read c pc []
  match v with
  | none => select e (.variant "_4") "core::option::Option::None"
  | some (m,_) =>
    let k ← select e (.variant "_4") "core::option::Option::Some"
    select (← read c k []) (.value "copy (_4 as variant core::option::Option::Some)._0.0")
      (toString m ++ "u16")

/-- Return only after the two constructors and a normal return.
No instruction on this suffix writes through the raw argument. -/
def finish {ε : Type} (c : Code) (pc : Nat) : Option (Except ε Unit) := do
  let e ← read c pc [
    ⟨"_11",.construct "()" none []⟩,
    ⟨"_0",.construct "core::result::Result<(), anyhow::Error>" (some 0) [.move "_11" .other]⟩]
  let k ← jump e
  let j ← jump (← read c k [])
  guard (read c j [] = some .ret)
  return .ok ()

def execute {α G ε : Type} (c f : Code) (project : α → Fields) (xs : List α) (g : G) :
    Option (Except ε Unit × G) := do
  let pc ← borrow c
  let found ← first f project xs
  let dst ← branch c pc found
  let result ← finish c dst
  return (result,g)

theorem object (x : Fields) : pick callback x = some (some x) := by rfl

theorem head {α : Type} (project : α → Fields) (x : α) (xs : List α) :
    first callback project (x::xs) = some (some (project x)) := by
  unfold first
  rw [List.findSomeM?_cons,object]
  rfl

theorem beginAt : borrow append = some 3 := by decide +kernel
theorem x86 (big : Bool) : branch append 3 (some (62,big)) = some 32 := by rfl
theorem empty : branch append 3 none = some 32 := by decide +kernel
theorem returned {ε : Type} : finish (ε := ε) append 32 = some (.ok ()) := by rfl

theorem unchanged {α G ε : Type} (project : α → Fields) (x : α) (xs : List α)
    (g : G) (machine : (project x).1 = 62) :
    execute (ε := ε) append callback project (x::xs) g = some (.ok (),g) := by
  have pair : project x = (62,(project x).2) := by rw [← machine]
  unfold execute
  rw [beginAt,head,pair]
  rfl

#print axioms object
#print axioms head
#print axioms beginAt
#print axioms x86
#print axioms empty
#print axioms returned
#print axioms unchanged
end Mir
end LinkReference.Equivalence.DriverDriveMember
