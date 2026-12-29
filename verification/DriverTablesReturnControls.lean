import DriverTablesReturn

namespace LinkReference.Equivalence.DriverTablesReturn.Controls
open DriverProductionObserve.BufferChain DriverWriters LinkRoutes

private def job : Job Nat where
  cut := 4
  copy := fun _ => (.ok (),⟨#[1,0,0,0]⟩)
  auxiliary := fun b => (.ok (),b)
  tail := fun b => (.error 9,b)
  headers := fun b => (.error 10,b)
  worker := none

private def dir : Directory := ⟨5,⟨#[65,0]⟩,8,⟨#[11,12]⟩⟩
private def start : ByteArray := ⟨#[0,0,0,0,44,45,46,47,48,49,50]⟩
private def runToTables (d : Except Nat Directory) :=
  let w := install job 42 d
  (content w start).bind (tables w)

-- Both unowned neighbors survive. In particular padding is a real store.
#guard (runToTables (.ok dir)).toOption.map ByteArray.data ==
  some #[1,0,0,0,44,65,0,0,11,12,50]
#guard trace (E := Nat) (.ok dir) == some [(5,65),(6,0),(7,0),(8,11),(9,12)]

-- A same-size row change must propagate to the returned bytes.
#guard (runToTables (.ok {dir with rows := ⟨#[12,11]⟩})).toOption.map ByteArray.data ==
  some #[1,0,0,0,44,65,0,0,12,11,50]

private def failure (d : Except Nat Directory) :=
  match runToTables d with
  | .error n => some n
  | .ok _ => none

#guard failure (.error 17) == some 17
#guard failure (.ok {dir with start := 3}) == some 42
#guard failure (.ok {dir with shoff := 6}) == some 42
#guard failure (.ok {dir with shoff := 10}) == some 42

-- Overlapping pieces distinguish the ordered interpreter from a reversal.
private def overlap : Pieces := [(4,⟨#[7,8]⟩),(5,⟨#[9]⟩)]
private def result (ps : Pieces) :=
  (tables {job with tail := copy 42 job.cut ps} start).toOption.map ByteArray.data

#guard result overlap == some (write start (stores overlap)).data
#guard result overlap != result overlap.reverse

end LinkReference.Equivalence.DriverTablesReturn.Controls
