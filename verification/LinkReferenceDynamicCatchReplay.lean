import LinkReferenceDynamicTlsStartup
import LinkReferenceDynamicRuntimeAbi
import LinkReferenceDynamicSearch

/-! Replay a C++ class handler against the descriptors and type table
of an audited glibc PIE. The native personality runs independently. -/
open LinkReference.Dynamic

open RuntimeCompare.Unwind (Source)
open RuntimeCompare.Unwind.Search (dispatch Decision matchesType)

private def renderName (name : LinkReference.Name) := String.ofList (name.map Char.ofNat)

private def render : Decision → String
  | .gap => "gap"
  | .propagate => "propagate"
  | .cleanup pad => s!"cleanup {pad}"
  | .handler pad index name =>
    let kind := (name.map renderName).getD "*"
    s!"handler {pad} {index} {kind}"

/-- Report each half-open call-site interval and the result for
each requested type, using the control bytes from the audited PIE. -/
private def search (x : TlsStartup.Image) (mem : Relr.Store.File) (sources : List String) :
    IO Unit := do
  unless !sources.isEmpty do throw (IO.userError "expected thrown types")
  for e in x.exceptions do
    for r in e.records do
      let a : Source := ⟨e.language,e.cie,e.slot,r⟩
      let some t := a.table | throw (IO.userError "undecodable LSDA")
      let data := a.loaded r.lsda mem
      unless a.Valid t && data == a.data do throw (IO.userError "invalid loaded LSDA")
      for c in t.sites do
        for source in sources do
          let some d := dispatch a data x.classes (ascii source) c.pc
            | throw (IO.userError "incomplete action search")
          unless dispatch a data x.classes (ascii source) (c.pc+c.size-1) == some d do
            throw (IO.userError "different decision inside a call site")
          IO.println s!"{r.row.span.start} {c.pc} {c.size} {source} {render d}"

/-- One row per imported throw type, one decision per possible handler.
The native replay resolves the same names at the requested versions. -/
private def imports : IO Unit := do
  for src in Cxx.typeNames do
    let mut row := ""
    for dst in Cxx.typeNames do
      let some accept := matchesType [] src dst
        | throw (IO.userError "unknown imported throw type")
      row := row.push (if accept then '1' else '0')
    let version := renderName (Cxx.typeVersion src)
    IO.println s!"{renderName src} {version} {RuntimeCompare.typeSize src} {row}"

def main (args : List String) : IO Unit := do
  if args == ["--imports"] then return ← imports
  let image::thrower::catcher::handler::sources := args
    | throw (IO.userError "expected PIE THROW.o CATCH.o HANDLER THROWN...")
  let objects ← [thrower,catcher].mapM fun (file : String) => IO.FS.readBinFile file
  let x ← IO.ofExcept (TlsStartup.ordinary (ascii "/lib64/ld-linux-x86-64.so.2") objects [] [] false none)
  let cert ← IO.ofExcept (TlsStartup.audit x (← IO.FS.readBinFile image))
  if handler == "--search" then return ← search x (Relr.Dynamic.memory cert.tls.obj.src cert.tls.obj.dir) sources
  let name := ascii handler
  unless !sources.isEmpty && !Cxx.imported name && x.exceptions.any (fun e =>
      e.records.any fun r => r.types.any (·.name == name)) do
    throw (IO.userError "missing typed handler or thrown types")
  for source in sources do
    let some selected := Rtti.conversion x.classes (ascii source) name
      | throw (IO.userError "incomplete class graph")
    IO.println (if selected.isSome then "match" else "skip")
