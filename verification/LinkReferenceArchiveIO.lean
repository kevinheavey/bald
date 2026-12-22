import LinkReferenceThin

/-! Open GNU, thin and BSD archives at the command boundary.
Resolve a relative external path against the archive directory.
Every nested reference to a file uses the same snapshot. -/
namespace LinkReference

def Archive.snapshot (name : String) (b : ByteArray) (whole : Bool) : IO Archive := do
  if isArchive b then return if Bsd.recognizes b then .bsd b else .regular b
  unless Thin.magic b do throw (IO.userError "expected archive")
  let dir := (System.FilePath.mk name).parent.getD "."
  let paths ← IO.ofExcept (Thin.paths b whole)
  let fs ← paths.mapM fun path => do
    let file := System.FilePath.mk path
    let src := if file.isAbsolute then file else dir / file
    return (path, ← IO.FS.readBinFile src)
  return .thin b fs

end LinkReference
