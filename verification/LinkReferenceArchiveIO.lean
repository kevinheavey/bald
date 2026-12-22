import LinkReferenceThin
import CoreLinkDisk

/-! Open GNU, thin and BSD archives at the command boundary.
Resolve a relative external path against the archive directory.
Every nested reference to a file uses the same snapshot. -/
namespace LinkReference
open CoreLink (Disk)

def Archive.snapshot [Disk m] (name : String) (b : ByteArray) (whole : Bool) : m Archive := do
  if isArchive b then return if Bsd.recognizes b then .bsd b else .regular b
  unless Thin.magic b do Disk.fail "expected archive"
  let dir := (System.FilePath.mk name).parent.getD "."
  let paths ← Disk.lift (Thin.paths b whole)
  let fs ← paths.mapM fun path => do
    let file := System.FilePath.mk path
    let src := if file.isAbsolute then file else dir / file
    return (path, ← Disk.read src.toString)
  return .thin b fs

end LinkReference
