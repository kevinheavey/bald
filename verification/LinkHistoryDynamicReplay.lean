import LinkHistoryDynamicIO

open LinkHistoryDynamic
open System (FilePath)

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
        | _ => throw (IO.userError "unknown dynamic role")
    let some runtime := keys.mapM String.toNat? | throw (IO.userError "invalid runtime key")
    let dir := FilePath.mk root
    let record ← readRecord dir role route runtime
    let c ← match check s record with
      | .error msg => throw (IO.userError s!"{dir}: {msg}")
      | .ok result => pure result
    if let some writes ← save dir s c.sample.request.edit c.sample.outcome then
      stores := stores + writes
      publications := publications + 1
      if c.sample.kind.warm then fast := fast + 1
      if writes == 0 then nulls := nulls + 1
    else
      failed := failed + 1
    s := advance s c.sample
  IO.println s!"Compared {publications} dynamic publications ({fast} fast) and {failed} refusals."
  IO.println s!"Fresh and sparse images agree after {stores} stores and {nulls} zero-store repairs."
