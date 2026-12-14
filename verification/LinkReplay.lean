import LinkCertificate

open LinkPlan LinkObjects LinkLayout

private def inputs (args : List String) : IO (List ByteArray × List String) := do
  let n :: paths := args | throw (IO.userError "count missing")
  let some k := n.toNat? | throw (IO.userError "invalid count")
  unless k ≤ paths.length do throw (IO.userError "missing input")
  return (← (paths.take k).mapM (fun p => IO.FS.readBinFile (System.FilePath.mk p)), paths.drop k)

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
  let mut total := 0
  let mut cold := []
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let route :: out :: freshPath :: rest := line.trim.splitOn " "
      | throw (IO.userError "missing output")
    let (direct,xs) ← inputs rest
    let (archive,gc :: assignments) ← inputs xs | throw (IO.userError "bad job")
    unless gc == "1" || gc == "0" do throw (IO.userError "bad GC option")
    let setting ← match assignments with
      | [] => pure none
      | [v] => do
        let some value := v.toNat? | throw (IO.userError "invalid assignment")
        pure (some value)
      | _ => throw (IO.userError "extra inputs")
    let source : Inputs := ⟨direct,archive,gc == "1",setting⟩
    let b ← IO.FS.readBinFile out
    let seen ← if route == "rejected" then do
      pure (Seen.rejected b (← IO.FS.readBinFile freshPath))
    else do
      unless ["null","patch","replace","full"].contains route do
        throw (IO.userError "unknown route")
      pure (Seen.published b)
    let (newCache,observed) ← match accept st.cache ⟨source,seen,cold⟩ with
      | .ok pair => pure pair
      | .error e => throw (IO.userError s!"{out}: {e}")
    let some (job,result) := observed | do
      refused := refused + 1
      continue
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
    st := ⟨result,newCache⟩
    count := count + 1
    total := total + result.image.fields.length
  unless count > 0 do throw (IO.userError "empty trace")
  IO.println s!"Reconstructed {count} pairs from ET_REL, {total} live fields including literal bytes, {refused} verified rejections."
