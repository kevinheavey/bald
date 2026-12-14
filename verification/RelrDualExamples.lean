import RelrObservations

/-!
Concrete histories of a directory and two mapped tables. Exercise all distinct
strategy choices for six edits including late refusal and table reuse.
-/
open Relr Relr.History Relr.Refinement Relr.Store Relr.FileHistory
open Relr.MappedHistory Relr.Dual

private def low : Nat := 0x4000
private def base : Nat := 0x8000
private def first : Nat := low + 256
private def second : Nat := low + 512

private def slots := [base, base+9, base+19, base+29, base+39, base+49, base+59, base+69, base+80]

private def maps : Layouts :=
  let ss : List Mapping.Segment := [⟨1, 0, low, 1024, 1024⟩, ⟨1,1024,base,256,512⟩]
  ⟨⟨ss,1280,low+8,low+24,slots⟩, low+40, low+56, ⟨0,96⟩⟩

private def initialFile (counted : Bool) : File :=
  let count := if counted then Rebuild.countKey else 0
  let table := serialize 8 false [36, first, 35, 0, 7, second, 8, 0, count, 0, 0, 0]
  -- An explicit relocation temporarily hides this nonzero original word.
  queue (fun _ => 0) [⟨0,table⟩, FileHistory.word 8 false (1024+9) 0x600d]

private def initialState : Plan := ⟨⟨[],0,fun p => if p == base+9 then 0x600d else 0,true⟩,[]⟩

private def patch (flip : Bool) (removed : List Nat) (records : Rows) (explicitRows : Rows := [])
    (capacity : Nat := 240) : Dual.Edit :=
  let rs := records.map fun r => Record.mk (base+r.1) r.2 true 0
  let cmd := Command.patch (fun p => p-base ∈ removed) rs (fun _ => true) 128
  ⟨⟨if flip then second else first, cmd⟩, if flip then first else second, capacity,
   explicitRows.map (fun r => (base+r.1,r.2))⟩

private def edits : List Dual.Edit :=
  [patch false [] [(0,55),(9,10),(19,20),(29,30),(39,40),(49,50),(59,60)],
   -- Two holes and no incoming row. The two last rows fill them in reverse.
   patch false [9,19] [(0,1),(0,2)],
   -- One hole and two incoming rows, including migration of a packed word.
   patch false [0,29] [(69,70)] [(0,987)],
   -- These edits would change the packed value, but conflict with
   -- a still-live explicit row or exceed the other table's capacity.
   patch false [] [(0,77)],
   patch false [0] [(0,78)] [] 23,
   -- Move the tables over each other's *old* bytes. Convert the explicit
   -- word back to a packed addend and retain both odd and even fields.
   patch true [0] [(0,2^64-2),(80,111)]]

private def workers (i : Nat) (ws : List Write) : Schedule ws :=
  let s := defaultSchedule (1 + i % 7) ws
  { s with workers := s.workers.reverse, parallel := (List.reverse_perm _).trans s.parallel }

private def verify (counted : Bool) (mask : Nat) : IO Unit := do
  let policy := fun i (_ : File) => mask.testBit i
  let some (file, log) := Dual.Rust.run maps policy workers 0 (initialFile counted) edits
    | throw (IO.userError "mixed history stopped")
  let (plan, expectedLog) := forecast maps initialState edits
  let some view := scan maps file | throw (IO.userError "missing dynamic values")
  let some ops := operations maps file | throw (IO.userError "mapped read failed")
  unless log == expectedLog &&
      log == [.both 8 144, .both 8 96, .both 0 120, .rightRefused, .rightRefused, .both 16 96] do
    throw (IO.userError s!"wrong decision log {repr log}")
  unless view.rows.length == 4 && (!counted || fetch 8 false file 72 == 4) &&
      fetch 8 false file 8 == second && fetch 8 false file 40 == first &&
      fetch 8 false file 24 == 16 && fetch 8 false file 56 == 96 do
    throw (IO.userError "incorrect table extents or count")
  -- The full rebuild retains source order. When both intermediate
  -- writes use in-place compaction, row 59 arrives before row 49.
  if counted && mask == 63 then
    unless view.rows.map Prod.fst == [base+59,base+49,base+69,base+39] do
      throw (IO.userError s!"unexpected sparse donor order {repr view.rows}")
  unless Mixed.ordered ops == Mixed.ordered plan.actions do
    throw (IO.userError "wrong action set")
  for bias in [0, 17, 2^64-1] do
    let fileAfter := applied maps file bias ops.reverse
    for (offset,value) in ([(0,2^64-2),(39,40),(49,50),(59,60),(69,70),(80,111)] : Rows) do
      unless Elf.peek 8 fileAfter (base+offset) == (bias+value) % (2^64) do
        throw (IO.userError s!"word {offset} at bias {bias}")
    -- The runtime anchor overflows at the last bias. The three removed
    -- slots are compared verbatim, including the old explicit destination.
    for site in maps.relr.fields do
      unless Pipeline.sample maps file base bias ops.reverse site == Pipeline.expected plan base site do
        throw (IO.userError s!"wrong observation at {site} with bias {bias}")
    unless Elf.peek 8 fileAfter (base+9) == 0x600d && fileAfter (base+88) == 0 do
      throw (IO.userError "stale row was loaded or trailing guard changed")

def main : IO Unit := do
  unless check 8 maps.relr && check 8 maps.rela do throw (IO.userError "invalid fixture mappings")
  -- The two refused edits issue no writes. The final move requires
  -- a rebuild. Only the first three choices can affect row order.
  for mask in [:8] do
    verify true (mask + 56)
  verify false 63
  IO.println "Checked nine mixed histories across six edits, sparse and full strategies, and three biases"
