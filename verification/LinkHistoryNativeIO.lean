import LinkHistoryNative
import LinkHistoryPlanIO
import LinkSnapshot

namespace LinkHistoryNative
open LinkObjects
open LinkObjects.Observed (Plan Kind)
open System (FilePath)

def readRecord (dir : FilePath) (route : String) : IO Observed.Record := do
  let text ← IO.FS.readFile (dir / "observed")
  unless text.endsWith "\n" do throw (IO.userError "truncated observation")
  let count := ((← dir.readDir).toList.filter (·.fileName.startsWith "obs-unit-")).length
  let raw ← (List.range count).mapM fun n => IO.FS.readBinFile (dir / s!"obs-unit-{n}")
  return ⟨route,(text.splitOn "\n").dropLast,raw⟩

def readMetadata (dir : FilePath) : IO (List String × ByteArray × ByteArray) := do
  let notes := (← IO.FS.readFile (dir / "dependencies")).splitOn " "
  let cache ← IO.FS.readBinFile (dir / "cache")
  let side ← IO.FS.readBinFile (dir / "replace")
  return (notes,cache,side)

def sample (dir : FilePath) (v : Invocation) (r : LinkInputs.Report) (record : Observed.Record)
    (file : ByteArray) (reference : FilePath) : IO Sample := do
  let some p ← Observed.readPlan dir record.route file
    | return ⟨v,r,record,.rejected file (← IO.FS.readBinFile reference)⟩
  let (notes,cache,side) ← readMetadata dir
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
