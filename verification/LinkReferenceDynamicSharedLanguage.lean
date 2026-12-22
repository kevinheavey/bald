import LinkReferenceDynamicTlsStartup

/-! A language runtime can be reached through a shared object without
a process entry stub. Keep ordinary ELF interposition for weak RTTI,
code and named TLS. DW.ref and the registration handle stay local. -/
namespace LinkReference.Dynamic.SharedLanguage
open Relr.Elf Relr.Elf.Objects

def requested (files : List FileInfo) : Bool :=
  files.any fun f => f.symbols.any fun s =>
    s.sect == 0 && s.binding != 0 &&
      (s.name == Batch.Handle.name || Cxx.imports.any (·.name == s.name) ||
       Libc.checks.any (·.name == s.name))

/-- Direct startup calls also need the language loader audit when
there is no explicit C++ runtime symbol in the object. -/
def fragments (objects : List ByteArray) (files : List FileInfo) : Except String Bool := do
  for b in objects, f in files do
    let some names := f.sections[sectionNames b]? | throw "missing section names"
    for s in f.sections do
      if s.size == 0 || s.flags &&& 7 != 6 then continue
      let name ← nameAt b names (number b (number b 40 8 + 64*s.index) 4)
      if LinkObjects.startup name s.flags then return true
  return false

def prepare (name : Name) (objects libs runtime : List ByteArray) (now : Bool)
    (runpath : Option Name) (output : OutputOptions) (rust : Option ByteArray)
    (version : Option Name := none) (script : VersionScript := {})
    (binding : LocalBinding := .ordinary) (live : Option Libc.Program := none) :
    Except String TlsStartup.Image := do
  checkPath runpath
  let std ← rust.mapM RustStd.read
  let ds ← TlsUse.inventory name libs
  need (!Libc.system std name && ds.direct.all fun n => !Libc.system std n)
    "reserved language runtime SONAME"
  let p ← match live with | some p => pure p | none => Libc.program objects std
  let abi := TlsStartup.runtimeImports std
  let boot : Batch.Startup :=
    {functions := TlsUse.service :: abi, handle := p.startup.handle,
     offers := some ds.offers, live := p.startup.live}
  let x ← p.assemble name version none (ds.ordinary.map InputFile.raw) (runtime.map InputFile.raw) boot script binding
  let j := x.job
  need (x.tls.isEmpty && !j.extended && j.imports.all (fun i => abi.contains i || ds.accepts i))
    "unsupported shared language import or executable relocation"
  need (j.exports.all fun s => s.kind != 6 ||
      (s.info == 0x16 && s.other == 0 && s.size > 0 && s.version.isNone && !s.name.contains 64))
    "expected strong unversioned public TLS definitions"
  let us := x.imported
  let ls := x.localSites
  let ss := x.staticSites
  need (TlsLocal.complete ls)
    "incomplete shared local-dynamic access"
  let j := TlsUse.reserve {j with now,runpath,output,needed := TlsUse.needed ds.direct j} us ls ss
  let j ← p.frames (TlsUse.layout us ls ss) x j
  let m := (TlsUse.layout us ls ss j).spots
  need (TlsUse.inRange m ls ss) "DTPOFF32 overflow"
  let j := {j with pieces := j.pieces.map (TlsUse.patchLocal m j us ls ss)}
  let (expected,descriptors) ← p.place x m
  return ⟨⟨j,us,ds.modules,ls,ss,ds.direct,TlsUse.service :: abi,TlsUse.place j us ls ss⟩,0,[],expected,descriptors,x.handle,x.labels,p.helpers⟩

def audit (x : TlsStartup.Image) (b : ByteArray) := TlsStartup.audit x b true

def link (x : TlsStartup.Image) : Except String ByteArray := do
  let some b := x.consumer.layout.build | throw "invalid language library layout"
  let _ ← audit x b
  return b

end LinkReference.Dynamic.SharedLanguage
