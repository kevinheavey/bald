import LinkHistoryDynamicRecords
import LinkHistoryPlanIO

open LinkHistoryDynamic
open LinkDelta.Dynamic
open System (FilePath)

def LinkHistoryDynamic.readRole (tag : String) : IO Role :=
  match tag with
    | "consumer" => pure Role.consumer
    | "provider" => pure Role.provider
    | "relay" => pure Role.relay
    | "scalars" => pure Role.scalars
    | "pointers" => pure Role.pointers
    | "scope" => pure Role.scope
    | _ => do
      let [label,value] := tag.splitOn "-" | throw (IO.userError "unknown dynamic role")
      let some n := value.toNat? | throw (IO.userError "invalid exit status")
      unless n < 256 do throw (IO.userError "invalid exit status")
      match label with
      | "exit" => pure (.entry n)
      | "nested" => pure (.nested n)
      | "read" => pure (.reading n)
      | "write" => pure (.writing n)
      | _ => throw (IO.userError "unknown dynamic role")

def LinkHistoryDynamic.readInvocation (dir : FilePath) (runtime : List Nat) (providers : Bool) :
    IO (Invocation × List String) := do
  let text ← IO.FS.readFile (dir / "observed")
  unless text.endsWith "\n" do throw (IO.userError "truncated dynamic observation")
  let log := (text.splitOn "\n").dropLast
  let some argv := log.head? | throw (IO.userError "missing argv")
  let "argv" :: args := argv.splitOn " " | throw (IO.userError "missing argv")
  let files ← (← (dir / "inputs").readDir).toList.filterMapM fun entry => do
    if !providers && (keyOf entry.fileName).toOption.isSome then return none
    return some (entry.fileName,← IO.FS.readBinFile entry.path)
  return (⟨args,fun path => files.lookup path,runtime⟩,log)

def LinkHistoryDynamic.readRecord (dir : FilePath) (role : Role) (route : String) (runtime : List Nat) :
    IO Record := do
  let (command,log) ← readInvocation dir runtime true
  let file ← IO.FS.readBinFile (dir / "warm")
  let outcome ← match ← LinkObjects.Observed.readPlan dir route file with
    | some p => pure (Outcome.published p file)
    | none => pure (Outcome.refused (← IO.FS.readBinFile (dir / "before")) file)
  let count := ((← dir.readDir).toList.filter (·.fileName.startsWith "obs-unit-")).length
  let raw ← (List.range count).mapM fun n => IO.FS.readBinFile (dir / s!"obs-unit-{n}")
  return ⟨command,route,log,raw,role,outcome⟩

def LinkHistoryDynamic.save (dir : FilePath) (s : Project) (edit : Edit) (outcome : Outcome) : IO (Option Nat) := do
  match update s.reference edit, outcome with
  | .ok u, .published .. =>
    let fresh ← IO.FS.readBinFile (dir / "fresh")
    unless u.file.data == fresh.data do throw (IO.userError s!"{dir}: sparse and fresh images differ")
    IO.FS.writeBinFile (dir / "repaired") u.file
    return some u.patch.writes.length
  | .error _, .refused .. => return none
  | _, _ => throw (IO.userError s!"{dir}: mismatched repair outcome")
