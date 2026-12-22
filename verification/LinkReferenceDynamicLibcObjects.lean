import LinkReferenceDynamicGcTables

/-! A glibc process can use the ordinary multi-object linker. Add the
entry stub before any input code, reserve its import, and give the
entire result to the same startup and application binding checks. -/
namespace LinkReference.Dynamic

def Batch.Input.labels (x : Batch.Input) :=
  runtimeLabels (x.files.map (·.info)) (x.groups.map fun g => (g.piece.label,g.slots))

namespace Libc
open Relr.Elf Relr.Elf.Objects

def cStartup : Batch.Startup :=
  { name := "main", space := (stub 0).length, fixed := [start], functions, tls := true }

def withStub (loader : Name) (x : Batch.Input) (now : Bool)
    (runpath : Option Name) (output : OutputOptions) : Except String (Job × Nat) := do
  need (x.files.all fun f => (Batch.globals f).all fun s =>
    s.name != ascii "_start" && s.name != start.name) "reserved startup definition"
  let some (_,offset) := x.job.startup | throw "missing startup"
  need (x.job.exports.head?.any (fun e => e.kind == 2 && e.name == ascii "main" &&
    e.value == offset) && offset ≥ cStartup.space) "invalid main function"
  let pieces := x.job.pieces.map fun p =>
    if p.label == ".text" then {p with content := stub offset ++ p.content.drop cStartup.space}
    else p
  return ({x.job with
            pieces, now, runpath, output, startup := some (loader,0),
            calls := call :: x.job.calls},offset)

/-- Select the language-specific inputs once, before choosing an
ordinary or TLS-aware placement for the resulting program. -/
structure Program where
  files : List Batch.ObjectFile
  exceptions : List Exceptions.Input
  classes : List Rtti.Node
  startup : Batch.Startup
  table : Option Batch.Group
  helpers : List GcHelpers.Helper

def program (objects : List ByteArray) (rust : Option RustStd.Library) :
    Except String Program := do
  let lang := (rust.map fun lib => Exceptions.Language.rust lib.soname).getD .staticRust
  let (files,exceptions,classes) ← Exceptions.collect lang objects
  let cxx := !classes.isEmpty || exceptions.any (·.language == .cxx) ||
    files.any fun f => (Batch.globals f).any fun s =>
      s.sect == 0 && Cxx.imports.any (·.name == s.name)
  let support := if cxx then Cxx.imports else Cxx.atExit :: (if rust.isSome then [Cxx.resume] else [])
  let support := if exceptions.any (·.language == .staticRust) then
    (support ++ unwindFunctions).eraseDups else support
  let boot := {cStartup with
    functions := functions ++ support ++ rust.toList.flatMap RustStd.Library.exports,
    addresses := if cxx then Cxx.types else []}
  return ⟨files,exceptions,classes,{boot with handle := true},none,[]⟩

def Program.assemble (p : Program) (name : Name) (version interp : Option Name)
    (libs runtime : List InputFile) (boot : Batch.Startup) (script : VersionScript := {})
    (binding : LocalBinding := .ordinary) : Except String Batch.Input := do
  let x ← Batch.assemble name version interp p.files libs runtime boot script binding
  GcTables.install x p.table p.exceptions

def Program.frames (p : Program) (layout : Job → Layout) (x : Batch.Input) (j : Job) :
    Except String Job := do
  if p.exceptions.isEmpty then
    FrameIndex.attach layout j (x.files.flatMap Batch.ObjectFile.frames) x.bases
  else Exceptions.attach layout p.exceptions (← Exceptions.order j p.exceptions) x.bases

def Program.place (p : Program) (x : Batch.Input) (m : Map) :
    Except String (List Exceptions.Expected × List Rtti.Entry) := do
  let expected ← p.exceptions.indexed.mapM fun (i,e) =>
    let ext := ((p.exceptions.take i).filter (·.language != .staticRust)).length
    Exceptions.place e (addr m ".eh_frame") (x.bases m) ext
  let descriptors ← p.classes.mapM (Rtti.place (x.bases m))
  return (expected,descriptors)

def ordinary (loader : Name) (objects : List ByteArray) (libs runtime : List InputFile)
    (now : Bool) (runpath : Option Name) (output : OutputOptions := {})
    (rust : Option RustStd.Library := none) (live : Option Program := none) : Except String Image := do
  checkPath runpath
  let p ← match live with | some p => pure p | none => program objects rust
  let x ← p.assemble (ascii "<main>") none (some loader) libs runtime p.startup
  let (base,offset) ← withStub loader x now runpath output
  let external := (x.job.imports.map Import.provider).filter (system rust)
  let j := {base with needed := external.eraseDups ++ x.job.needed}
  let j ← p.frames plan x j
  let l := plan j
  let m := l.spots
  let tls := ExecTls.fields x.tls m (threadPointer l)
  let fields := j.fields m ++ j.fixups.fields m ++ tls
  let final := if tls.isEmpty then j else {j with pieces := j.pieces.map (ExecTls.patch m tls)}
  let (expected,descriptors) ← p.place x m
  return ⟨final,fields,addr m ".text"+offset,expected,final.fixups,rust,x.tls,descriptors,x.handle,x.labels,p.helpers⟩

/-- Use ordinary packing for C++ exception groups and when a C
object needs GOT operands, zero-fill or dynamic pointers. -/
def needsBatch (b : ByteArray) : Except String Bool := do
  let f ← readInfoAs 8 1 b
  let some strings := f.sections[sectionNames b]? | throw "missing section names"
  need (strings.kind == 3) "expected section name table"
  let mut ordinary := f.symbols.any (fun s => s.kind == 10 || s.binding == 2 || s.other != 0 ||
    LinkIndex.isCommon s.sect || s.name == Batch.Handle.name)
  for s in f.sections do
    if s.flags &&& 2 == 0 || s.size == 0 then continue
    let name ← nameAt b strings (number b (number b 40 8+64*s.index) 4)
    if LinkObjects.startup name s.flags || isExceptionTable name || LinkProperty.note s name then return true
    if LinkObjects.isTls s.flags then continue
    let rows := LinkObjects.rowOffsets f s
    if LinkArrays.isArray s.kind || s.kind == 8 || (s.flags &&& 1 != 0 && !rows.isEmpty) ||
        rows.any (fun p => gotKind (number b (p+8) 4) || [19,20,21,22,34,35].contains (number b (p+8) 4) ||
          Batch.conditionalAt b s (number b p 8) (number b (p+8) 4) (number b (p+16) 8) ||
          (number b (p+8) 4 == 2 && f.symbols[number b (p+12) 4]?.any (·.sect == 0))) then
      ordinary := true
  return ordinary

def prepareMany (loader : Name) (b : ByteArray) (more : List ByteArray) (now : Bool)
    (rust : Option ByteArray) (runpath : Option Name) (libs runtime : List InputFile)
    (output : OutputOptions := {}) : Except String Image := do
  let plain := libs.map InputFile.bytes
  let extra := runtime.map InputFile.bytes
  if rust.isSome || !more.isEmpty || (← needsBatch b) ||
      (snapshots plain extra).any (fun s => (readLibrary s).toOption.isNone) then
    return ← ordinary loader (b::more) libs runtime now runpath output (← rust.mapM RustStd.read)
  prepare loader b now rust runpath plain extra output

end Libc
end LinkReference.Dynamic
