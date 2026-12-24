import CoreLinkDisk

/-! Find libraries and scripts in the search directories. -/
namespace LinkReference.ScriptSource
open CoreLink (Disk)

/-- A file that is there and that the link can use. GNU ld goes on after one for another machine. -/
def usable [Disk m] (suits : String → m Bool) (path : String) : m Bool := do
  if ← Disk.present path then suits path else return false

/-- Bare paths are tried as written. Library requests search the
supplied directories in order. -/
def locate [Disk m] (suits : String → m Bool) (dirs : List String) (name : String) (library : Bool) : m String := do
  if name.isEmpty || name.contains '\x00' then Disk.fail "invalid script filename"
  let p := System.FilePath.mk name
  if !library || p.isAbsolute then
    if ← usable suits name then return name
  if !p.isAbsolute then
    for d in dirs do
      let path := System.FilePath.mk d / p
      if ← usable suits path.toString then return path.toString
  Disk.fail s!"missing linker input {name}"

/-- Each directory offers its shared library before its archive. A
later directory is consulted only when an earlier one has neither that suits. -/
def library [Disk m] (suits : String → m Bool) (dirs : List String) (name : String) (static : Bool) : m String := do
  if let some file := name.dropPrefix? ":" then return ← locate suits dirs file.toString true
  unless static do
    for d in dirs do
      for ext in [".so",".a"] do
        let path := System.FilePath.mk d / s!"lib{name}{ext}"
        if ← usable suits path.toString then return path.toString
  for d in dirs do
    let path := System.FilePath.mk d / s!"lib{name}.a"
    if ← usable suits path.toString then return path.toString
  Disk.fail s!"cannot find -l{name}"

end LinkReference.ScriptSource
