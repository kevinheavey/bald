import LinkPatchGroupedIO
import LinkPatchRefresh
open LinkPatch LinkPatch.Predict Relr.Elf

/-! Build the window or mixed queue and output before either native
process runs. The emitted queue includes raw input inside protected
intervals. The reverse-order replay checks every copied piece. -/
def main (args : List String) : IO Unit := do
  let (cache,args) := Stored.options args
  let (groups,args) := match args with
    | "--grouped"::path::rest => (some path,rest)
    | _ => (none,args)
  let previous :: before :: now :: result :: plan :: names := args |
    throw (IO.userError "usage: LinkPatchBulk [--cache CACHE DATA TEMPLATE] [--grouped HEADERS] PREVIOUS BEFORE_DIR CURRENT_DIR RESULT PLAN OBJECT ...")
  let load (path : String) := names.mapM fun (name : String) =>
    IO.FS.readBinFile (System.FilePath.mk path / name)
  let old ← IO.FS.readBinFile previous
  let prior ← load before
  let current ← load now
  let p ← IO.ofExcept (predict old prior current groups.isNone)
  Stored.check cache old prior current names groups.isNone p
  let data ← match groups with
    | none => do
      unless Launch.onlyWindows (bytes old) p.edits do throw (IO.userError "non-window operation")
      let ops := Launch.windows (bytes old) p.edits
      let data := Queue.encode old.size ops
      IO.ofExcept (Queue.verify old.size ops data)
      IO.FS.writeBinFile plan data
      pure data
    | some headers => do
      let ops := Mixed.forecast old p
      let c := Grouped.capture old.size ops
      Grouped.save headers plan c
      let issued ← Grouped.load headers plan
      IO.ofExcept (Grouped.verify old.size ops issued)
      pure issued.data
  let out ← IO.ofExcept (Parallel.run old data)
  unless out.data == p.out.data do throw (IO.userError "incorrect patch forecast")
  IO.FS.writeBinFile result p.out
