import LinkInvocation

open LinkPlan LinkObjects LinkLayout

private def snapshot (dir : System.FilePath) (args : List String) : IO Invocation := do
  let cmd ← IO.ofExcept (LinkConfig.parse args)
  let names := cmd.regular ++ cmd.archive.toList ++ cmd.script.toList
  let files ← names.eraseDups.mapM fun (name : String) => do
    return (name, ← IO.FS.readBinFile (dir / name))
  return ⟨args, fun name => match files.lookup name with
    | some b => .ok b
    | none => .error s!"missing {name}"⟩

private def check (path : String) (j : Job) (c : Cache) : IO Output := do
  let b ← IO.FS.readBinFile path
  match audit j c b with
  | .ok o => return o
  | .error e => throw (IO.userError s!"{path}: {e}")

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut st : State := ⟨⟨[],⟨0,[],fun _ => 0⟩⟩,[]⟩
  let mut count := 0
  let mut refused := 0
  let mut forwarded := 0
  let mut total := 0
  let mut cold := []
  let mut last := none
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let route :: out :: freshPath :: dir :: args := line.trim.splitOn " "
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
    let attempt ← match Record.decode ⟨invocation,seen,cold⟩ with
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
    let some (job,result) := observed | do
      refused := refused + 1
      continue
    last := some b
    let reference ← check freshPath job []
    let rev : Revision := ⟨job.source, result.layout, result.image.size, reference.layout,
      reference.image.size, route != "full", cold⟩
    let (choice,next) := step st rev
    unless choice == (if rev.reuse then .patch else .full) &&
        observations result == observations reference &&
        observations next.out == observations reference do
      throw (IO.userError s!"failed to reconstruct {out}")
    if count == 0 then
      -- Both a disallowed placement and a bad row must be recoverable.
      -- Keep these old and poisoned rows in front of later generations.
      cold := newCache.map (fun r => {r with result := none}) ++ newCache
      let damaged := {rev with proposed := [], size := 0, reuse := true, external := cold}
      let (retried,rebuilt) := step st damaged
      unless retried == .full && observations rebuilt.out == observations result do
        throw (IO.userError "missing placement did not retry the fresh layout")
      let noRoom := {damaged with fallback := [], fullSize := 0}
      unless (step st noRoom).1 == .refused do
        throw (IO.userError "missing both placements should decline")
      unless newCache.any (fun r => r.result.isSome) &&
          newCache.all (fun r => cached job.source.input cold r.key == r.result) do
        throw (IO.userError "stale binding survived admission")
    -- Repair the next revision from the physical bytes even when result
    -- is a logical direct reconstruction. Repair needs no old field list.
    st := ⟨⟨result.layout,⟨b.size,[],Relr.Elf.bytes b⟩⟩,newCache⟩
    count := count + 1
    total := total + result.image.fields.length
  unless count > 0 do throw (IO.userError "empty trace")
  IO.println s!"Reconstructed {count} pairs from ET_REL ({forwarded} forwarded), {total} live fields including literal bytes, {refused} verified rejections."
