import DriverWriterInstall

namespace LinkReference.Equivalence.DriverWriterInstall.Controls
open DriverProductionObserve.BufferChain DriverStaticSchedule

private def start : ByteArray := ⟨#[0,1,2,3,4,5,6,7]⟩
private def input : Input Nat where
  cut := 4
  pieces := [(1,⟨#[11,12]⟩),(2,⟨#[22]⟩)]
  directory := .ok ⟨5,⟨#[55]⟩,7,⟨#[77]⟩⟩
  bad := 13
  header := DriverHeaderReturn.copy 17 ⟨[99],[]⟩

private def result (v : Input Nat) :=
  (run (job v) (.ok start)).bind fun x => x.toOption.map ByteArray.data

-- Check both gaps, the overwritten share, table padding and the late header.
#guard result input == some #[99,11,22,3,4,55,0,77]
#guard result {input with pieces := input.pieces.reverse} == some #[99,11,12,3,4,55,0,77]
#guard result {input with cut := 6} == none

-- The failed second copy leaves the first in place. The untouched right
-- borrow is still attached, even though no successful image is projected.
private def short := job {input with cut := 2, pieces := [(1,⟨#[11]⟩),(2,⟨#[22]⟩)]}
#guard (side short start).2.data == #[0,11,2,3,4,5,6,7]
example : contentResult (capture (⟨none,none,none,none⟩ :
    DriverProductionObserve.WriterShortcut.Fields Unit Unit Unit) short) start =
    some (.error 13) := by rfl

-- A refused directory prevents the failing header from replacing its error.
example : run (job {input with directory := .error 23, header := fun _ => .error 17})
    (.ok start) = some (.error 23) := by rfl
end LinkReference.Equivalence.DriverWriterInstall.Controls
