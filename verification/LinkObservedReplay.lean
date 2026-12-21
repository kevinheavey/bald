import LinkDiscovery
import LinkPatchEvidence
import LinkHistoryNativeIO
import LinkHistorySections
import LinkSnapshot

open LinkObjects LinkObjects.Observed
open System (FilePath)

private def load (dir : FilePath) (route : String) : IO Observed.Record := do
  let text ← IO.FS.readFile (dir / "observed")
  unless text.endsWith "\n" do throw (IO.userError "truncated observation")
  let count := ((← dir.readDir).toList.filter (·.fileName.startsWith "obs-unit-")).length
  let raw ← (List.range count).mapM fun n => IO.FS.readBinFile (dir / s!"obs-unit-{n}")
  return ⟨route,(text.splitOn "\n").dropLast,raw⟩

private def negative (r : Observed.Record) (v : Invocation) (report : LinkInputs.Report)
    (i : LinkResolve.Input) : IO Unit := do
  if let .ok _ := identify r v report i then
    throw (IO.userError "accepted modified observed call or input")

private def replaceLine (r : Observed.Record) (key replacement : String) : Observed.Record :=
  {r with lines := r.lines.map (fun s => if s.startsWith key then replacement else s)}

/-- A fast route bypasses archive expansion. A full route reports
the final order of lazy members, separately from file-table order. -/
private def orderFor (k : Kind) (i : LinkResolve.Input) : List String :=
  if k.warm then [] else
    (LinkDiscovery.explain (LinkDiscovery.ordinal i) i.mode i.archive.length i.regular i.archive).map
      LinkDiscovery.Event.member

def main (opts : List String) : IO Unit := do
  let decisions := opts == ["--decisions"]
  unless opts.isEmpty || opts == ["--sections"] || decisions do
    throw (IO.userError "usage: LinkObservedReplay [--sections|--decisions]")
  let mut sections := 0
  let stdin ← IO.getStdin
  let mut last := none
  let mut kinds : List Kind := []
  let mut full := 0
  let mut warm := 0
  let mut refused := 0
  let mut members := 0
  let mut ordered := 0
  let mut units := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let route :: path :: reference :: root :: args := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "incomplete invocation")
    let dir := FilePath.mk root
    let v ← snapshot dir args
    let cmd ← IO.ofExcept (LinkConfig.parse args)
    let src ← IO.ofExcept (v.inputs cmd)
    let report : LinkInputs.Report := ⟨cmd.regular,cmd.archive,cmd.script,src⟩
    let r ← load dir route
    let file ← IO.FS.readBinFile path
    let step ← LinkHistoryNative.sample dir v report r file reference
    if decisions then
      if cmd.incremental then throw (IO.userError "expected the ordinary cache")
      if route == "patch" then
        let (some old, .published (.patch _ data) _ _ _ _) := (last,step.outcome)
          | throw (IO.userError "comparison missing its patch")
        let raw ← IO.FS.readBinFile (dir / "comparison-inputs")
        let flags ← IO.FS.readBinFile (dir / "comparison-tags")
        let replay ← IO.ofExcept (LinkPatch.Decision.run old raw flags data)
        unless replay.data == file.data do throw (IO.userError "comparison file differs")
    let verified ← match LinkHistoryNative.verify last step with
      | .error msg => throw (IO.userError s!"{dir}: {msg}")
      | .ok result => pure result
    if opts == ["--sections"] || decisions then
      match LinkHistoryNative.Sections.count step with
      | .error msg => throw (IO.userError s!"{dir}: {msg}")
      | .ok n => sections := sections + n
    let k := verified.val
    let i ← if k.success then do
        pure (← IO.ofExcept src.read).source.input
      else do
        pure (← IO.ofExcept (decode src.regular src.archive src.setting)).1
    if !kinds.contains k then LinkHistoryNative.controls last step k
    last := LinkHistoryNative.advance last step
    kinds := k :: kinds
    if !k.success then
      refused := refused + 1
      negative (replaceLine r "rollback " "rollback err") v report i
    let order := (← IO.FS.lines (dir / "order")).toList
    unless order == orderFor k i do throw (IO.userError s!"{dir}: archive selection order mismatch")
    ordered := ordered + order.length
    if k.warm then
      warm := warm + 1
      negative {r with lines := r.lines.erase "cached"} v report i
      negative {r with raw := [file]} v report i
    else
      full := full + 1
      units := units + r.raw.length
      members := members + src.archive.length
      negative {r with raw := r.raw.reverse} v report i
      negative (replaceLine r "selected " "selected 0") v report i
      if !src.archive.isEmpty then
        negative {r with raw := r.raw.dropLast} v report i
    negative (replaceLine r "argv " "argv") v report i
    negative (replaceLine r "config " "config") v report i
    negative (replaceLine r "fast " "fast err") v report i
    negative {r with lines := r.lines.dropLast} v report i
    negative {r with route := if k.warm then "full" else "null"} v report i
    if k.success then
      negative (replaceLine r "commit " "commit err") v report i
      negative (replaceLine r "publish " "publish err") v report i
  if decisions then
    unless kinds.reverse == Kind.cold :: List.replicate warm Kind.patch && warm > 0 do
      throw (IO.userError "expected ordinary patches after a cold publication")
  else
    unless [Kind.cold,.retry,.replace,.patch,.nullHit].all kinds.contains &&
        refused > 0 && members > 0 && ordered > 0 do throw (IO.userError "missing observed paths")
  if opts == ["--sections"] || decisions then
    unless sections > 0 do throw (IO.userError "expected complete sections")
    IO.println s!"Verified {sections} complete live sections in both Bald and fresh Lean images."
  IO.println s!"Replayed {warm} fast links from predecessor bytes and observed plans against fresh Lean links."
  IO.println s!"Observed {full} full preparations ({units} units, {members} members, {ordered} pulls, {refused} refused) and {warm} fast completions."
