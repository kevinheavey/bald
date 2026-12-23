import CoreLinkDisk

/-! Find libraries and scripts in the search directories. -/
namespace LinkReference.ScriptSource
open CoreLink (Disk)

/-- Bare paths are tried as written. Library requests search the
supplied directories in order. -/
def locate [Disk m] (dirs : List String) (name : String) (library : Bool) : m String := do
  if name.isEmpty || name.contains '\x00' then Disk.fail "invalid script filename"
  let p := System.FilePath.mk name
  if !library || p.isAbsolute then
    if ← Disk.present name then return name
  if !p.isAbsolute then
    for d in dirs do
      let path := System.FilePath.mk d / p
      if ← Disk.present path.toString then return path.toString
  Disk.fail s!"missing linker input {name}"

/-- Each directory offers its shared library before its archive. A
later directory is consulted only when an earlier one has neither. -/
def library [Disk m] (dirs : List String) (name : String) (static : Bool) : m String := do
  if let some file := name.dropPrefix? ":" then return ← locate dirs file.toString true
  unless static do
    for d in dirs do
      for ext in [".so",".a"] do
        let path := System.FilePath.mk d / s!"lib{name}{ext}"
        if ← Disk.present path.toString then return path.toString
  for d in dirs do
    let path := System.FilePath.mk d / s!"lib{name}.a"
    if ← Disk.present path.toString then return path.toString
  Disk.fail s!"cannot find -l{name}"

end LinkReference.ScriptSource
