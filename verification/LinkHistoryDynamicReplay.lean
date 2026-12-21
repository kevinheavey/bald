import LinkHistoryDynamicRecords
import LinkHistoryPlanIO

open LinkHistoryDynamic
open LinkDelta.Dynamic
open System (FilePath)

private def load (dir : FilePath) (role : Role) (route : String) (runtime : List Nat) :
    IO Record := do
  let text ← IO.FS.readFile (dir / "observed")
  unless text.endsWith "\n" do throw (IO.userError "truncated dynamic observation")
  let log := (text.splitOn "\n").dropLast
  let some argv := log.head? | throw (IO.userError "missing argv")
  let "argv" :: args := argv.splitOn " " | throw (IO.userError "missing argv")
  let files ← (← (dir / "inputs").readDir).toList.mapM fun entry => do
    pure (entry.fileName,← IO.FS.readBinFile entry.path)
  let command : Invocation := ⟨args,fun path => files.lookup path,runtime⟩
  let file ← IO.FS.readBinFile (dir / "warm")
  let outcome ← match ← LinkObjects.Observed.readPlan dir route file with
    | some p => pure (Outcome.published p file)
    | none => pure (Outcome.refused (← IO.FS.readBinFile (dir / "before")) file)
  let count := ((← dir.readDir).toList.filter (·.fileName.startsWith "obs-unit-")).length
  let raw ← (List.range count).mapM fun n => IO.FS.readBinFile (dir / s!"obs-unit-{n}")
  return ⟨command,route,log,raw,role,outcome⟩

private def repair (dir : FilePath) (s : Project) (e : Sample) : IO (Option Nat) := do
  match update s.reference e.request.edit, e.outcome with
  | .ok u, .published .. =>
    let fresh ← IO.FS.readBinFile (dir / "fresh")
    unless u.file.data == fresh.data do throw (IO.userError s!"{dir}: sparse and fresh images differ")
    IO.FS.writeBinFile (dir / "repaired") u.file
    return some u.patch.writes.length
  | .error _, .refused .. => return none
  | _, _ => throw (IO.userError s!"{dir}: mismatched repair outcome")

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut s : Project := ⟨fun _ => none,fun _ => none⟩
  let mut publications := 0
  let mut fast := 0
  let mut failed := 0
  let mut nulls := 0
  let mut stores := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let tag :: route :: root :: keys := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "incomplete dynamic invocation")
    let role ← match tag with
      | "consumer" => pure Role.consumer
      | "provider" => pure Role.provider
      | "relay" => pure Role.relay
      | "pointers" => pure Role.pointers
      | "scope" => pure Role.scope
      | _ => do
        let [label,value] := tag.splitOn "-" | throw (IO.userError "unknown dynamic role")
        let some n := value.toNat? | throw (IO.userError "invalid exit status")
        unless n < 256 do throw (IO.userError "invalid exit status")
        match label with
        | "exit" => pure (.entry n)
        | "nested" => pure (.nested n)
        | _ => throw (IO.userError "unknown dynamic role")
    let some runtime := keys.mapM String.toNat? | throw (IO.userError "invalid runtime key")
    let dir := FilePath.mk root
    let record ← load dir role route runtime
    let c ← match check s record with
      | .error msg => throw (IO.userError s!"{dir}: {msg}")
      | .ok result => pure result
    if let some writes ← repair dir s c.sample then
      stores := stores + writes
      publications := publications + 1
      if c.sample.kind.warm then fast := fast + 1
      if writes == 0 then nulls := nulls + 1
    else
      failed := failed + 1
    s := advance s c.sample
  IO.println s!"Compared {publications} dynamic publications ({fast} fast) and {failed} refusals."
  IO.println s!"Fresh and sparse images agree after {stores} stores and {nulls} zero-store repairs."
