import LinkPatchGroupedIO
open LinkPatch
open LinkPatch.Receipt Relr.Elf System

private def trial : String → IO Trial
  | "accepted" => pure .accepted
  | "removed" => pure .removed
  | "busy" => pure .busy
  | "denied" => pure .denied
  | _ => throw (IO.userError "unknown patch completion")

private def ifPresent (path : FilePath) : IO (Option ByteArray) := do
  if ← path.pathExists then return some (← IO.FS.readBinFile path)
  return none

private def ranges (path : FilePath) : IO (Option (List (Nat × Nat))) := do
  let some b ← ifPresent path | return none
  unless b.size % 16 == 0 do throw (IO.userError "truncated dirty interval")
  return some ((List.range (b.size / 16)).map fun k =>
    (number b (16*k) 8, number b (16*k+8) 8))

def main (args : List String) : IO Unit := do
  let (groups,args) := match args with
    | "--grouped"::path::rest => (some path,rest)
    | _ => (none,args)
  let [name,whereAt,count,priorId,currentId,forecast,predicted] := args
    | throw (IO.userError "usage: LinkPatchReceiptReplay [--grouped HEADERS] TRIAL DIR THREADS OLD_ID END_ID FORECAST PREDICTED")
  let t ← trial name
  let dir : FilePath := whereAt
  let some threads := count.toNat? | throw (IO.userError "invalid worker count")
  let load (file : String) := IO.FS.readBinFile (dir / file)
  let old ← load "previous"
  unless old == (← load "obs-patch-before") do throw (IO.userError "wrong patch predecessor")
  let terminal ← ifPresent (dir / "out")
  unless terminal.isNone == (currentId == "-") do throw (IO.userError "wrong output presence")
  let record : Record := {
    rows := (← IO.FS.lines (dir / "events")).toList
    mapped := ← ifPresent (dir / "obs-patch-after")
    ranges := ← ranges (dir / "obs-patch-dirty")
    published := ← ifPresent (dir / "obs-patch-installed")
    opened := ← ifPresent (dir / "obs-patch-cache")
    visible := terminal.map (currentId,·)
    finalCache := ← load "cache" }
  let new ← IO.FS.readBinFile predicted
  let prior ← load "prior-cache"
  match groups with
  | none =>
    IO.ofExcept (replay t priorId threads old new prior
      (← IO.FS.readBinFile forecast) (← load "obs-patch-plan") record)
  | some headers =>
    IO.ofExcept (Grouped.replay t priorId threads old new prior
      (← Grouped.load headers forecast)
      (← Grouped.load (dir / "obs-patch-groups") (dir / "obs-patch-plan")) record)
