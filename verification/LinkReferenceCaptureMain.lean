import LinkReferenceCaptureReport

/-! Replay links that `bald-validate-capture` recorded.

    LinkReferenceCaptureMain [--json] --replay-capture DIR SHA256 [--after DIR SHA256]...

Each DIR is a capture and SHA256 the digest of its manifest, which has to come from
elsewhere. The first is the latest link. The others are earlier ones, oldest first. Each
output is compared with its own command. Only files in the captures are opened.

The exit status is 0 if all agree, 1 if an output is wrong, 2 if a link is not
supported and 3 if a capture is damaged or incomplete. -/
namespace LinkReference.Captured
open CoreLink Std

private def usage :=
  "usage: LinkReferenceCaptureMain [--json] --replay-capture DIR SHA256 [--after DIR SHA256]..."

private structure Request where
  directory : String
  pin : String

private def request (directory pin : String) : Except Fault Request :=
  if directory.isEmpty || !isDigest pin then .error (.usage s!"expected a capture directory and its SHA-256 digest\n{usage}")
  else .ok ⟨directory,pin⟩

/-- The captures of a command line, oldest first. -/
private def parse : List String → Except Fault (List Request)
  | "--replay-capture"::directory::pin::rest => do
    let last ← request directory pin
    let rec earlier : List String → Except Fault (List Request)
      | [] => .ok []
      | "--after"::directory::pin::rest => return (← request directory pin)::(← earlier rest)
      | _ => .error (.usage usage)
    return (← earlier rest) ++ [last]
  | _ => .error (.usage usage)

private def evidence (r : Result α) : Try α := ExceptT.mk (pure (r.mapError .evidence))

/-- Read a regular file. A capture has nothing else. -/
private def open_ (path : System.FilePath) : Try ByteArray := do
  let read : IO (Result ByteArray) := do
    try
      if (← path.symlinkMetadata).type == .file then return .ok (← IO.FS.readBinFile path)
      return .error s!"{path}: expected a regular file"
    catch e => return .error (toString e)
  evidence (← (read : IO _))

/-- Read and hash the very buffer given to the planner, even for a repeated read.
Only the names still owed an integrity check survive between reads. -/
private def fetch (directory : System.FilePath) (pending : IO.Ref (HashSet String))
    (digest : String) : Try (Blob digest) := do
  let b ← evidence (Blob.check digest (← open_ (directory / digest)))
  pending.modify (·.erase digest)
  return b

private def replay (r : Request) : Try Stage := do
  let directory := System.FilePath.mk r.directory
  let source ← evidence (Blob.check r.pin (← open_ (directory / "manifest.json")))
  let some text := String.fromUTF8? source.val | throw (.evidence "manifest.json is not UTF-8 text")
  let manifest ← evidence (Manifest.parse text)
  let table ← evidence manifest.table
  let pending ← IO.mkRef (HashSet.ofList (manifest.rows.filterMap (·.digest)))
  let disk : Source := ⟨manifest.directory,table,fetch directory pending⟩
  -- Even an unsupported command must not hide missing or damaged evidence.
  let plan : Try ((args : List String) × Prepared disk args) := do
    let args ← ExceptT.mk (pure (manifest.command.mapError .unsupported))
    return ⟨args,← prepare disk args⟩
  let result ← ExceptT.mk (Except.ok <$> plan.run)
  if let .error (.evidence e) := result then throw (.evidence e)
  for digest in (← pending.get) do
    if digest != manifest.output then
      discard <| evidence (Blob.check digest (← open_ (directory / digest)))
  let output ← evidence (Blob.check manifest.output (← open_ (directory / manifest.output)))
  let ⟨command,prepared⟩ ← ExceptT.mk (pure result)
  let verified ← ExceptT.mk (pure (judge prepared output.val))
  if let some (some old) := table[normal manifest.directory verified.state.job.output]? then
    if old != manifest.output then throw (.evidence "inconsistent observations of the output")
  return ⟨manifest,command,verified.counts⟩

def run (args : List String) : IO UInt32 := do
  let json := args.head? == some "--json"
  let mut stages := #[]
  let mut fault := none
  let mut pins := []
  match parse (if json then args.drop 1 else args) with
  | .error e => fault := some e
  | .ok requests =>
    pins := requests.map (·.pin)
    for r in requests do
      match ← (replay r).run with
      | .error e =>
        fault := some e
        break
      | .ok stage => stages := stages.push stage
  if json then
    let argv := (← IO.appPath).toString::args
    IO.println (record argv pins stages.toList fault).compress
  else match fault with
    | some f =>
      if stages.size+1 < pins.length then IO.eprintln s!"earlier capture {stages.size+1} failed"
      IO.eprintln f.status.2.2
    | none =>
      for s in stages do
        IO.println s.counts.summary
        for name in s.counts.missed do IO.println s!"Did not reach {name}."
  return (fault.map (·.status.1)).getD 0

end LinkReference.Captured

def main (args : List String) : IO UInt32 := LinkReference.Captured.run args
