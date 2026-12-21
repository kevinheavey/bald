import LinkHistoryNative
import LinkSnapshot

namespace LinkHistoryNative
open LinkObjects
open LinkObjects.Observed (Plan Kind)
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

def sample (dir : FilePath) (v : Invocation) (r : LinkInputs.Report) (record : Observed.Record)
    (file : ByteArray) (reference : FilePath) : IO Sample := do
  let patch ← evidence dir "patch" "plan"
  let stores ← evidence dir "stores" "queue"
  if record.route == "rejected" then
    unless patch.isNone && stores.isNone do
      throw (IO.userError s!"{dir}: unexpected stores on rejection")
    return ⟨v,r,record,.rejected file (← IO.FS.readBinFile reference)⟩
  let p ← match patch,stores with
    | some (before,data),none => pure (Plan.patch before data)
    | none,some (before,data) => pure (Plan.replace before data)
    | none,none =>
      pure (if record.route == "null" then Plan.unchanged else .expanded file)
    | some _,some _ => throw (IO.userError s!"{dir}: two producers")
  let notes := (← IO.FS.readFile (dir / "dependencies")).splitOn " "
  let cache ← IO.FS.readBinFile (dir / "cache")
  let side ← IO.FS.readBinFile (dir / "replace")
  return ⟨v,r,record,.published p notes cache side file⟩

def flip (b : ByteArray) := b.set! 0 (b.get! 0 ^^^ 1)

private def reject (last : Option ByteArray) (k : Kind) (p : Plan) : IO Unit := do
  if let .ok _ := p.apply last k then throw (IO.userError "accepted altered store plan")

/-- Exercise the explicit obligations on the actual observed plans.
A finished executable can never stand in for the writes of a fast path. -/
def controls (last : Option ByteArray) (s : Sample) (k : Kind) : IO Unit := do
  let .published p notes cache side file := s.outcome | return
  if k.warm then
    reject none k p
    reject last k (.expanded file)
    let bad := {s with outcome := .published p notes cache side (flip file)}
    let .error "published bytes differ from repair plan" := verify last bad
      | throw (IO.userError "accepted modified publication or failed before comparison")
  match p with
  | .patch before data =>
    reject last k (.patch (flip before) data)
    reject last k (.patch before (data.extract 0 (data.size-1)))
    reject last k (.replace before data)
  | .replace before data =>
    reject last k (.replace (flip before) data)
    reject last k (.replace before (data.extract 0 (data.size-1)))
    reject last k (.patch before data)
  | _ => pure ()

end LinkHistoryNative
