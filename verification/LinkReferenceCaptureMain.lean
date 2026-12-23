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

private abbrev Try := ExceptT Fault IO

private def evidence (r : Result α) : Try α := ExceptT.mk (pure (r.mapError .evidence))

/-- Read a regular file. A capture has nothing else. -/
private def open_ (path : System.FilePath) : Try ByteArray := do
  let read : IO (Result ByteArray) := do
    try
      if (← path.symlinkMetadata).type == .file then return .ok (← IO.FS.readBinFile path)
      return .error s!"{path}: expected a regular file"
    catch e => return .error (toString e)
  evidence (← (read : IO _))

/-- Every file of a capture, checked against its name. -/
private def contents (directory : System.FilePath) (digests : List String) : Try (HashMap String Blob) := do
  let mut tasks := #[]
  for digest in digests do
    let bytes ← open_ (directory / digest)
    tasks := tasks.push (Task.spawn fun _ => Blob.check digest bytes)
  let mut blobs := {}
  for task in tasks do
    let blob ← evidence task.get
    blobs := blobs.insert blob.digest blob
  return blobs

private def replay (r : Request) : Try Stage := do
  let directory := System.FilePath.mk r.directory
  let source ← evidence (Blob.check r.pin (← open_ (directory / "manifest.json")))
  let some text := String.fromUTF8? source.bytes | throw (.evidence "manifest.json is not UTF-8 text")
  let manifest ← evidence (Manifest.parse text)
  let blobs ← contents directory (manifest.output::manifest.rows.filterMap (·.digest)).eraseDups
  let table ← evidence (manifest.table blobs)
  let some output := blobs[manifest.output]? | throw (.evidence "missing output")
  let command ← ExceptT.mk (pure (manifest.command.mapError .unsupported))
  let verified ← ExceptT.mk (pure (judge (files manifest.directory table) command output.bytes))
  if let some (some old) := table[normal manifest.directory verified.state.job.output]? then
    if old.digest != output.digest then throw (.evidence "inconsistent observations of the output")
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
