import LinkHistoryStores

namespace LinkObjects.Observed
open System (FilePath)

private def evidence (dir : FilePath) (stem : String) (suffix : String) :
    IO (Option (ByteArray × ByteArray)) := do
  let before := dir / s!"obs-{stem}-before"
  let data := dir / s!"obs-{stem}-{suffix}"
  unless (← before.pathExists) == (← data.pathExists) do
    throw (IO.userError s!"{dir}: incomplete {stem} evidence")
  if ← before.pathExists then
    return some (← IO.FS.readBinFile before,← IO.FS.readBinFile data)
  return none

/-- A null hit needs no stores. A rejection has no producer at all. -/
def readPlan (dir : FilePath) (route : String) (file : ByteArray) : IO (Option Plan) := do
  let patch ← evidence dir "patch" "plan"
  let stores ← evidence dir "stores" "queue"
  if route == "rejected" then
    unless patch.isNone && stores.isNone do
      throw (IO.userError s!"{dir}: unexpected stores on rejection")
    return none
  let p ← match patch,stores with
    | some (before,data),none => pure (Plan.patch before data)
    | none,some (before,data) => pure (Plan.replace before data)
    | none,none =>
      pure (if route == "null" then Plan.unchanged else .expanded file)
    | some _,some _ => throw (IO.userError s!"{dir}: two producers")
  return some p

end LinkObjects.Observed
