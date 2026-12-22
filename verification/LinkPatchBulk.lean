import LinkPatchQueue
import LinkPatchRefresh
open LinkPatch LinkPatch.Predict Relr.Elf

/-! Build the full window queue and output before either native
process runs. The emitted queue includes raw input inside protected
intervals. The reverse-order replay checks every copied piece. -/
def main (args : List String) : IO Unit := do
  let (cache,args) := Stored.options args
  let previous :: before :: now :: result :: plan :: names := args |
    throw (IO.userError "usage: LinkPatchBulk [--cache CACHE DATA TEMPLATE] PREVIOUS BEFORE_DIR CURRENT_DIR RESULT PLAN OBJECT ...")
  let load (path : String) := names.mapM fun (name : String) =>
    IO.FS.readBinFile (System.FilePath.mk path / name)
  let old ← IO.FS.readBinFile previous
  let prior ← load before
  let current ← load now
  let p ← IO.ofExcept (predict old prior current true)
  Stored.check cache old prior current names true p
  unless Launch.onlyWindows (bytes old) p.edits do throw (IO.userError "non-window operation")
  let ops := Launch.windows (bytes old) p.edits
  let data := Queue.encode old.size ops
  IO.ofExcept (Queue.verify old.size ops data)
  let out ← IO.ofExcept (Parallel.run old data)
  unless out.data == p.out.data do throw (IO.userError "incorrect window forecast")
  IO.FS.writeBinFile plan data
  IO.FS.writeBinFile result p.out
