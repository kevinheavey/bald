import LinkHistoryDynamicIO
import LinkHistoryTls

open LinkHistoryDynamic (Role Project readRecord save)
open LinkHistoryTls
open System (FilePath)

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut s : Project := ⟨fun _ => none,fun _ => none⟩
  let mut fast := 0
  let mut published := 0
  let mut failed := 0
  let mut nulls := 0
  let mut stores := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [tag,route,root] := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "incomplete TLS invocation")
    let role ← match tag with
      | "provider" => pure Role.provider
      | "consumer" => pure Role.consumer
      | _ => throw (IO.userError "expected TLS provider or consumer")
    let dir := FilePath.mk root
    let r ← readRecord dir role route []
    let a ← match verify s r with
      | .error msg => throw (IO.userError s!"{dir}: {msg}")
      | .ok result => pure result
    if let some writes ← save dir s a.command.edit r.outcome then
      stores := stores + writes
      published := published + 1
      if a.command.kind.warm then fast := fast + 1
      if writes == 0 then nulls := nulls + 1
    else
      failed := failed + 1
    s := a.next
  IO.println s!"Compared {published} TLS publications ({fast} fast). Refused {failed}."
  IO.println s!"Fresh and sparse images agree after {stores} stores and {nulls} zero-store repairs."
