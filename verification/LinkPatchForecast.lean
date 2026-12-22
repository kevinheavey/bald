import LinkPatchPredict
open LinkPatch LinkPatch.Predict LinkObjects

/-- Supply only the last ELF and the before/after object lists.
Print the writes in producer order, including the actual gap bytes. -/
def main (args : List String) : IO Unit := do
  let mode :: previous :: before :: now :: result :: names := args |
    throw (IO.userError "usage: LinkPatchForecast MODE PREVIOUS BEFORE_DIR CURRENT_DIR RESULT OBJECT ...")
  unless mode == "output" || mode == "hashed" do throw (IO.userError "unknown cache mode")
  let load (path : String) := names.mapM fun (name : String) =>
    IO.FS.readBinFile (System.FilePath.mk path / name)
  let old ← IO.FS.readBinFile previous
  let current ← load now
  let pred ← IO.ofExcept (predict old (← load before) current (mode == "hashed"))
  let fresh ← IO.ofExcept (LinkReference.Runtime.link (request current))
  let layout ← IO.ofExcept (LinkReference.auditImage pred.job fresh)
  IO.ofExcept (Unwind.audit current pred.job layout fresh true)
  for w in Selection.requests (Relr.Elf.bytes old) pred.edits do
    IO.println (String.intercalate " " ((toString w.offset) :: w.bytes.map toString))
  IO.FS.writeBinFile result pred.out
