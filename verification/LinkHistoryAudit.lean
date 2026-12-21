import LinkHistoryDelta
import LinkPlacement
import LinkSnapshot
import LinkDependencies
import LinkUnwind

open LinkPlan LinkObjects LinkLayout

private def check (path : String) (j : Job) (objects : List ByteArray) : IO Output := do
  let b ← IO.FS.readBinFile path
  match audit j [] b with
  | .ok o =>
    IO.ofExcept (Unwind.audit objects j o.layout b)
    return o
  | .error e => throw (IO.userError s!"{path}: {e}")

def auditHistory (emitDir : Option System.FilePath := none)
    (baseline : Option ByteArray := none) : IO Unit := do
  let stdin ← IO.getStdin
  let mut st : State := ⟨⟨[],⟨0,[],fun _ => 0⟩⟩,[]⟩
  let mut count := 0
  let mut refused := 0
  let mut forwarded := 0
  let mut total := 0
  let mut cold := []
  let mut last := none
  let mut lean : LinkDelta.State Cache := ⟨baseline,[]⟩
  let mut stores := 0
  let mut unchanged := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let route :: out :: freshPath :: dir :: args := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "missing output")
    let invocation ← snapshot dir args
    let b ← IO.FS.readBinFile out
    let seen ← if route == "rejected" then do
      pure (Seen.rejected b (← IO.FS.readBinFile freshPath))
    else do
      unless ["null","patch","replace","full"].contains route do
        throw (IO.userError "unknown route")
      pure (Seen.published b)
    IO.ofExcept (follows last seen)
    let attempt ← match CommandRecord.decode ⟨invocation,seen,cold⟩ with
      | .ok a => pure a
      | .error e => throw (IO.userError s!"{dir}: {e}")
    -- Try the direct certificate first. The manifest contains no indication
    -- of whether the published file used a forwarding entry.
    let (newCache,observed) ← match accept st.cache attempt with
      | .ok pair => pure pair
      | .error e => do
        if route == "rejected" then throw (IO.userError s!"{out}: {e}")
        match accept st.cache {attempt with seen := .forwarded b} with
        | .ok pair =>
          forwarded := forwarded + 1
          pure pair
        | .error err => throw (IO.userError s!"{out}: {e}, {err}")
    let edit := LinkHistoryReference.repair lean ⟨invocation,cold⟩
    let some (job,result) := observed | do
      IO.ofExcept (LinkHistoryReference.refusal invocation)
      let .error "unresolved symbol or duplicate definition" := edit
        | throw (IO.userError s!"{dir}: unexpected incremental Lean result")
      lean := LinkDelta.commit edit
      refused := refused + 1
      continue
    let notes := (← IO.FS.readFile (System.FilePath.mk dir / "dependencies")).splitOn " "
    IO.ofExcept (dependencies invocation notes)
    last := some b
    let objects := attempt.source.regular ++ attempt.source.archive
    IO.ofExcept (Unwind.audit objects job result.layout b)
    let proposal ← IO.ofExcept (Placement.audit invocation job result.layout b
      (← IO.FS.readBinFile (System.FilePath.mk dir / "cache"))
      (← IO.FS.readBinFile (System.FilePath.mk dir / "replace")))
    let reference ← check freshPath job objects
    let leanImage ← match LinkHistoryReference.comparePublication invocation objects job with
      | .ok file => pure file
      | .error e => throw (IO.userError s!"{dir}: fresh Lean comparison: {e}")
    -- The repair planner received the previous Lean file, before the fresh
    -- link. Exercise both implementations and check the generated queue.
    let updated ← IO.ofExcept edit
    unless updated.file.data == leanImage.data do
      throw (IO.userError s!"{dir}: incremental Lean output differs")
    let noWrites := updated.patch.writes.isEmpty
    unless noWrites == ((LinkDelta.resize lean.input leanImage.size).data == leanImage.data) do
      throw (IO.userError s!"{dir}: incorrect null edit")
    if noWrites then unchanged := unchanged + 1
    stores := stores + updated.patch.writes.length
    lean := LinkDelta.commit edit
    let rev : Revision := ⟨job.source, proposal, result.image.size, reference.layout,
      reference.image.size, route != "full", cold⟩
    let (choice,next) := LinkComdat.stepMir st rev
    unless choice == (if rev.reuse then .patch else .full) &&
        observations result == observations reference &&
        observations next.out == observations reference do
      throw (IO.userError s!"failed to reconstruct {out}")
    if count == 0 then
      -- Both a disallowed placement and a bad row must be recoverable.
      -- Keep these old and poisoned rows in front of later generations.
      cold := newCache.map (fun r => {r with result := none}) ++ newCache
      let damaged := {rev with proposed := [], size := 0, reuse := true, external := cold}
      let (retried,rebuilt) := LinkComdat.stepMir st damaged
      unless retried == .full && observations rebuilt.out == observations result do
        throw (IO.userError "missing placement did not retry the fresh layout")
      let noRoom := {damaged with fallback := [], fullSize := 0}
      unless (LinkComdat.stepMir st noRoom).1 == .refused do
        throw (IO.userError "missing both placements should decline")
      unless newCache.any (fun r => r.result.isSome) &&
          newCache.all (fun r => cached job.source.input cold r.key == r.result) do
        throw (IO.userError "stale binding survived admission")
    -- Repair the next revision from the physical bytes even when result
    -- is a logical direct reconstruction. Repair needs no old field list.
    st := ⟨⟨result.layout,⟨b.size,[],Relr.Elf.bytes b⟩⟩,newCache⟩
    if let some dir := emitDir then
      IO.FS.withFile (dir / toString count) .writeNew fun f => f.write updated.file
    count := count + 1
    total := total + result.image.fields.length
  unless count > 0 do throw (IO.userError "empty trace")
  IO.println s!"Incremental Lean ELF writer issued {stores} stores, {unchanged} edits needed none."
  IO.println s!"Reconstructed {count} pairs and fresh Lean links from ET_REL ({forwarded} forwarded), {total} live fields including literal bytes, {refused} verified rejections."
