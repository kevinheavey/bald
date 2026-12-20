import RelrRustHistory

/-!
Use the ELF supplied at the beginning as the only file input. After each
request compare individual queued writes, the entire resulting file, and
the records recovered by reopening the image. Snapshots never initialize
a later step. The fixture has a metadata PT_LOAD at 2^32 and a data PT_LOAD
at 0x4000. Its three dynamic tags begin at file offset 256.
-/
open Relr Relr.Refinement Relr.History Relr.Store Relr.FileHistory

private def layout : Layout :=
  let fields := [0, 8, 16, 504, 512, 520, 1016, 1024, 1032, 1536, 2048, 2058, 2066,
    4094, 4102, 6144, 8184].map (fun i => 0x4000 + i)
  let offset := fun a => if 2^32 ≤ a then a - 2^32 else 0x3000 + (a - 0x4000)
  ⟨fields, offset, 0x5000, 264, 280⟩

private def numbers (s : String) : IO (List Nat) := do
  if s.isEmpty then return []
  (s.splitOn ",").mapM fun field => do
    let some n := field.toNat? | throw (IO.userError s!"expected a number, got {field}")
    return n

private def snapshot (s : String) : IO (Array Nat) := do
  let pairs ← numbers s
  unless pairs.length % 2 == 0 do throw (IO.userError "truncated run")
  let data := pairs.toArray
  let mut result : List Nat := []
  let mut total := 0
  for i in [:pairs.length / 2] do
    let n := data[2*i]!
    let b := data[2*i+1]!
    unless n > 0 && b < 256 && total + n ≤ layout.size do
      throw (IO.userError "bad run in ELF snapshot")
    total := total + n
    result := List.replicate n b ++ result
  unless total == layout.size do throw (IO.userError "wrong file length")
  return result.reverse.toArray

private def parseRows : List Nat → IO (List Record × List Nat)
  | [] => pure ([], [])
  | site :: kind :: symbol :: addend :: rest => do
    let r : Record := ⟨site, addend, kind == 8, symbol⟩
    let (rows, residual) ← parseRows rest
    let skipped := if packed r then residual else [site,kind,symbol,addend] ++ residual
    return (r :: rows, skipped)
  | _ => throw (IO.userError "truncated record")

private def report : Status → String
  | .published n => s!"published,{n}"
  | .unmapped => "unmapped"
  | .tooLarge => "tooLarge"
  | _ => "unexpected"

private def flatten (ws : List Write) :=
  ws.flatMap fun a => a.offset :: a.bytes.length :: a.bytes

/-- Exercise several piece sizes with worker order reversed. -/
private def reverseOrder (i : Nat) (ws : List Write) : Schedule ws :=
  let order := defaultSchedule (1 + i % 17) ws
  { order with
    workers := order.workers.reverse
    parallel := (List.reverse_perm _).trans order.parallel }

def main : IO Unit := do
  let input ← IO.getStdin
  let mut bytes ← snapshot (← input.getLine).trimAscii.toString
  let mut disk : Disk := ⟨asFile bytes, true⟩
  let mut plan : Decisions.Plan := ⟨[0x4000,0x4008,0x41f8], 2, memory 8 false layout disk.bytes, true⟩
  unless (reopen 8 false layout disk).image.table == (Decisions.render 8 false plan).image.table do
    throw (IO.userError "expected a padded initial table")
  let mut count := 0
  let mut loadedCount := 0
  let mut published := 0
  for i in [:48] do
    let line ← input.getLine
    let [args, gone, payload, outcome, queued, skipped, reopened, image] := line.trimAscii.toString.splitOn "|"
      | throw (IO.userError s!"malformed request {i+1}")
    let [address, capacity] ← numbers args | throw (IO.userError "bad destination")
    let removed ← numbers gone
    let (rows, rest) ← parseRows (← numbers payload)
    let req : Request := ⟨address, .patch removed.contains rows (fun _ => true) capacity⟩
    let (predicted, decision) := Decisions.predict 8 false plan (command 8 layout req)
    let expected := forecastWrites 8 false layout plan [req]
    let actual := issued 8 false layout disk req
    let prior : List Write := [⟨0,[127,69,76,70]⟩]
    let some mir := RustEdit.transaction layout address capacity (reopen 8 false layout disk).image.table
      removed.contains rows layout.fields.contains prior
      | throw (IO.userError s!"MIR arithmetic failed at edit {i+1}")
    let residualFields := fun (xs : List Record) => xs.map fun (r : Record) => (r.site, r.addend, r.relative, r.symbol)
    let leftover := match decision with
      | .published _ => some (residualFields (RustEdit.residual rows))
      | _ => none
    unless mir.status == decision && mir.writes == prior ++ actual &&
        mir.remaining.map residualFields == leftover do
      throw (IO.userError s!"MIR transaction differs at edit {i+1}")
    unless actual == expected && flatten actual == (← numbers queued) do
      throw (IO.userError s!"write queue mismatch at edit {i+1}")
    let some (next, [status]) := scheduledRun 8 false layout reverseOrder i disk [req]
      | throw (IO.userError s!"scheduled store failed at edit {i+1}")
    unless status == decision && report decision == outcome do
      throw (IO.userError s!"publication decision mismatch at edit {i+1}")
    let residual := match status with | .published _ => rest | _ => []
    unless residual == (← numbers skipped) do
      throw (IO.userError s!"residual records mismatch at edit {i+1}")
    let actualFile ← snapshot image
    -- materialize_step proves this finite replay equivalent to step's
    -- functional file. Use the same reversed schedule at every check.
    let schedule := reverseOrder i actual
    let copies := schedule.workers ++ serial actual schedule.order
    unless copies.all (fun a => decide (stop a ≤ layout.size)) do
      throw (IO.userError s!"out-of-range write at edit {i+1}")
    let expectedFile := materialize bytes copies
    unless actualFile == expectedFile do
      for j in [:layout.size] do
        if actualFile[j]! != expectedFile[j]! then
          throw (IO.userError s!"file byte mismatch at edit {i+1}, offset {j}")
      throw (IO.userError "file length mismatch")
    bytes := expectedFile
    disk := ⟨asFile bytes, next.present⟩
    unless (reopen 8 false layout next).image.table == (reopen 8 false layout disk).image.table do
      throw (IO.userError s!"scheduled table mismatch at edit {i+1}")
    plan := predicted
    let sites := visits 8 false layout disk
    let live := sites.flatMap fun p => [p,8,0,memory 8 false layout disk.bytes p]
    unless sites == canonical plan.sites && live == (← numbers reopened) do
      throw (IO.userError s!"reopened records mismatch at edit {i+1}")
    let bias := 2^64 - 1
    let loaded := loadArray 8 false layout bias bytes sites
    let actualLoad := memory 8 false layout (asFile loaded)
    let forecast := freshLoader 8 bias (freshInitial plan.sites plan.words)
    for p in layout.fields do
      unless actualLoad p == forecast p do
        throw (IO.userError s!"loaded field mismatch at edit {i+1}, address {p}")
    count := count + actual.length
    loadedCount := loadedCount + sites.length
    if let .published _ := decision then published := published + 1
  unless (← input.getLine).isEmpty do throw (IO.userError "unexpected trailing request")
  unless published == 36 do throw (IO.userError "unexpected publication count")
  IO.println s!"Checked 48 ELF images, {count} ordered writes and {loadedCount} reopened RELR records"
