import Aeneas.Control.Data

/-! Checks on the typed writes exported by Aeneas. A site is accepted only
when it has one definition in its basic block. -/
open Aeneas.Control.Data
namespace Observe

abbrev Definition := Nat × String × Rhs

def writes (table : Table) (expected : List Definition) : Bool :=
  expected.all fun (pc, dest, value) => at? table pc dest == some value

/-- A byte assignment on ImageMut borrows the image and calls
IndexMut before the following block writes through the result. -/
def imageByte (image index : String) : Rhs :=
  .call "bald_parallel_write::image::{impl core::ops::index::IndexMut<usize, u8> for bald_parallel_write::image::ImageMut<'_0>}::index_mut"
    [.move image .other,.move index .usize]

def byteStore (t : Table) (pc : Nat) (ref image index : String) : Option Int := do
  guard (writes t [(pc,image,.other "&mut (*_1)"),(pc,ref,imageByte image index)])
  let .use (.int .u8 n) ← at? t (pc+1) ("(*" ++ ref ++ ")") | none
  return n

private def containsPath (path : List Char) : List Char → Bool
  | [] => false
  | c :: cs => path.isPrefixOf (c :: cs) || containsPath path cs

/-- Match the FnOnce implementation of a closure type, ignoring
instantiation arguments such as compiler-generated lifetimes. -/
def callsOnce (stem name : String) :=
  "::call_once".toList.isSuffixOf name.toList &&
    containsPath (" for " ++ stem ++ "<").toList name.toList

def fieldArgs (table : Table) (pc : Nat) (place ty : String) : Option (List Arg) := do
  let some (.construct name none args) := at? table pc place | none
  guard (name == ty)
  return args

def argValue (bindings : List (String × Nat)) : Arg → Option (Scalar × Nat)
  | .int t (.ofNat n) => some (t, n)
  | .copy p t | .move p t => (bindings.lookup p).map (t, ·)
  | _ => none

/-- Replace a unique typed definition while retaining the surrounding graph. -/
def change (t : Table) (edit : Definition) : IO Table := do
  let (pc, dest, value) := edit
  let some old := at? t pc dest | throw (IO.userError s!"ambiguous edit bb{pc} {dest}")
  if old == value then throw (IO.userError s!"ineffective edit bb{pc} {dest}")
  let some row := t.row? pc | throw (IO.userError s!"absent bb{pc}")
  return t.withRow pc (row.map fun w => if w.place == dest then ⟨dest, value⟩ else w)

def rejectChanges (t : Table) (accept : Table → Bool) (edits : List Definition) : IO Unit := do
  unless accept t do throw (IO.userError "original operand check failed")
  for edit in edits do
    if accept (← change t edit) then throw (IO.userError s!"undetected change {repr edit}")

end Observe
