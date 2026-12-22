import LinkHistoryClientsDriver
import LinkHistoryDynamicIO

/-! Replay one command per line. Read the native publication *after*
applying a fast proposal and checking every affected installed client. -/
open LinkHistoryClients LinkHistoryClients.Elf
open LinkHistoryDynamic (readInvocation)
open LinkObjects.Observed (readPlan)
open System (FilePath)

private def mode : String → IO Mode
  | "functions" => pure .functions
  | "library" => pure .library
  | "language" => pure .language
  | "startup" => pure .startup
  | _ => throw (IO.userError "expected a client mode")

private def entry (dir : FilePath) (path tag route : String) (keys : List String) : IO Entry := do
  let some dst := path.toNat? | throw (IO.userError "invalid destination")
  let some runtime := keys.mapM String.toNat? | throw (IO.userError "invalid dependency")
  let (command,log) ← readInvocation dir runtime true
  let count := ((← dir.readDir).toList.filter (·.fileName.startsWith "obs-unit-")).length
  let raw ← (List.range count).mapM fun n => IO.FS.readBinFile (dir / s!"obs-unit-{n}")
  return ⟨dst,← mode tag,command,raw,route,log⟩

private def compareFiles (dir : FilePath) (t : Directory Source) (dst : Nat) : IO Unit := do
  let some a := t.files.reference dst | throw (IO.userError "missing reference publication")
  let some b := t.files.native dst | throw (IO.userError "missing native publication")
  unless (← IO.FS.readBinFile (dir / "warm")).data == b.data do
    throw (IO.userError "different native publication")
  unless (← IO.FS.readBinFile (dir / "fresh")).data == a.data do
    throw (IO.userError "different fresh link")
  IO.FS.writeBinFile (dir / "repaired") a

structure Result where
  current : Directory Source := empty
  accepted : Nat := 0
  fast : Nat := 0
  checked : Nat := 0
  refused : Nat := 0
  withheld : Nat := 0

private def command (prior : Result) (action : String) (dir : FilePath) (e : Entry) : IO Result := do
  let s := prior.current
  let d ← IO.ofExcept (parse s.files e)
  let file ← if d.kind.warm || !d.kind.success then pure ByteArray.empty
    else IO.FS.readBinFile (dir / "warm")
  let p ← readPlan dir e.route file
  if !d.kind.success then
    unless action == "refuse" && p.isNone do throw (IO.userError "unpublished candidate")
    let before ← IO.FS.readBinFile (dir / "before")
    let after ← IO.FS.readBinFile (dir / "warm")
    let _ ← IO.ofExcept (refusal (s := s) d before after)
    return {prior with refused := prior.refused+1}
  let some plan := p | throw (IO.userError "missing native plan")
  if action == "withhold" then
    let isolated ← IO.ofExcept (candidate policy true (alone s) (d.change (s := s) plan))
    match d.stage (s := s) plan with
    | .ok _ => throw (IO.userError "expected a broken incumbent")
    | .error why =>
      compareFiles dir isolated e.dst
      IO.println s!"Withheld replacement at {e.dst} after checking an installed consumer ({why})."
      return {prior with withheld := prior.withheld+1}
  unless action == "accept" do throw (IO.userError "unexpected client action")
  let t ← IO.ofExcept (d.stage (s := s) plan)
  compareFiles dir t e.dst
  let affected := (retained s e.dst).countP (fun r => e.dst ∈ r.keys)
  return {prior with
    current := t
    accepted := prior.accepted+1
    fast := prior.fast+d.kind.warm.toNat
    checked := prior.checked+affected}

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut result : Result := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let action :: path :: tag :: route :: root :: keys := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "incomplete client invocation")
    let dir := FilePath.mk root
    try
      result ← command result action dir (← entry dir path tag route keys)
    catch err => throw (IO.userError s!"{dir}: {err}")
  IO.println (s!"Compared {result.accepted} publications ({result.fast} fast), " ++
    s!"{result.checked} incumbent checks, {result.refused} refused, {result.withheld} withheld.")
