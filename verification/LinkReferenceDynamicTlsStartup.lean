import LinkReferenceDynamicTlsLanguage

/-! A glibc PIE can have both its own static TLS block and TLS symbols
resolved in one or more direct DSOs. Only offsets into the executable
are known at link time. Keep imported words in the loader's GOT. -/
namespace LinkReference.Dynamic.TlsStartup
open Relr.Elf Relr.Elf.Objects

def requested (objects : List ByteArray) : Except String Bool := do
  let files ← objects.mapM (readInfoAs 8 1)
  let tls := (files.flatMap (·.symbols.toList)).filter fun s =>
    s.kind == 6 && s.binding != 0 && !TlsLocal.moduleSymbol s
  let (imports,defs) := tls.partition (·.sect == 0)
  return imports.any fun s => !defs.any (·.name == s.name)

def runtimeImports (std : Option RustStd.Library) :=
  Libc.functions ++ Cxx.imports ++ std.toList.flatMap RustStd.Library.exports

def languageDependency (b : ByteArray) :=
  (Relr.Dynamic.readDir b).toOption.any fun d =>
    d.needed.any fun n => Libc.system none n || (ascii "libstd-").isPrefixOf n

structure Image where
  consumer : TlsUse.Image
  main : Nat
  tls : List ExecTls.Use
  exceptions : List Exceptions.Expected
  classes : List Rtti.Entry
  handle : Option Nat
  labels : List RuntimeLabel

def prepare (loader : Name) (objects libs : List ByteArray)
    (now : Bool := false) (runpath : Option Name := none)
    (output : OutputOptions := {}) (rust : Option ByteArray := none)
    (runtime : List ByteArray := []) (live : Option Libc.Program := none) : Except String Image := do
  checkPath runpath
  let std ← rust.mapM RustStd.read
  let name := ascii "<main>"
  let ds ← TlsUse.inventory name libs
  need (ds.direct.all fun n => !Libc.system std n) "reserved TLS dependency"
  let p ← match live with | some p => pure p | none => Libc.program objects std
  let boot := {p.startup with
    functions := p.startup.functions ++ [TlsUse.service], offers := some ds.offers,
    copySources := some ds.copyScope}
  let x ← p.assemble name none (some loader) (ds.ordinary.map InputFile.raw) (runtime.map InputFile.raw) boot
  need (!x.job.indirectDependencies && x.job.resolvers.slots.isEmpty &&
    !x.job.exports.any (·.kind == 10)) "unsupported indirect TLS dependency"
  let us := x.imported
  need ((!ds.modules.isEmpty || (libs ++ runtime).any languageDependency) && x.job.imports.all fun i =>
      (Libc.start :: boot.functions).contains i || ds.accepts i)
    "expected imports from the runtime and TLS providers"
  let (base,offset) ← Libc.withStub loader x now runpath output
  let j := TlsUse.reserve {base with needed := TlsUse.needed ds.direct base} us [] []
  let j ← p.frames (TlsUse.layout us [] []) x j
  let l := TlsUse.layout us [] [] j
  let fs := ExecTls.fields x.tls l.spots (Libc.threadPointer l)
  let j := {j with pieces := j.pieces.map (ExecTls.patch l.spots fs)}
  let (expected,descriptors) ← p.place x l.spots
  return ⟨⟨j,us,ds.modules,[],[],ds.direct,TlsUse.service :: runtimeImports std⟩,addr l.spots ".text"+offset,x.tls,expected,descriptors,x.handle,x.labels⟩

/-- A regular program with executable copies can share the application
scope, startup and language checks even with no imported TLS fields. -/
def ordinary (x : Libc.Image) : Except String Image := do
  let j := x.job
  need (!j.copies.isEmpty && !j.indirectDependencies && j.resolvers.slots.isEmpty &&
    !j.exports.any (·.kind == 10)) "unsupported indirect function in language startup"
  let names := j.needed.filter (!Libc.system x.rust ·)
  return ⟨⟨j,[],[],[],[],names,runtimeImports x.rust⟩,x.main,x.tls,x.exceptions,x.classes,x.handle,x.labels⟩

def Image.fields (x : Image) :=
  let y := x.consumer
  let m := y.layout.spots
  y.job.fields m ++ y.job.fixups.fields m ++ ExecTls.fields x.tls m (Libc.threadPointer y.layout)

def Installed (x : Image) (b : ByteArray) (o : Relr.Dynamic.Mixed.Image) (shared := false) :=
  let y := x.consumer
  let m := y.layout.spots
  (if shared then
    y.job.startup = none ∧ x.main = 0 ∧ x.tls.isEmpty = true ∧ number b 24 8 = 0 ∧
    (o.dir.ss.any (·.kind == 3)) = false
  else Libc.EntryAt y.job m x.main b o.dir.needed o.raw o.ver) ∧
  LinkLayout.Valid ⟨b.size,x.fields,bytes b⟩ ∧
  ExecTls.Checked x.tls m (Libc.threadPointer y.layout) x.fields (TlsUse.Safe y o b.size) b

instance (x b o shared) : Decidable (Installed x b o shared) := by
  unfold Installed
  infer_instance

structure Certificate (x : Image) (b : ByteArray) (shared := false) where
  tls : TlsUse.Certificate x.consumer b
  installed : Installed x b tls.obj shared
  language : Language x.consumer tls.obj b x.exceptions x.classes x.handle shared

def audit (x : Image) (b : ByteArray) (shared := false) : Except String (Certificate x b shared) := do
  let c ← TlsUse.audit x.consumer b
  if h : Installed x b c.obj shared then
    if lang : Language x.consumer c.obj b x.exceptions x.classes x.handle shared then
      return ⟨c,h,lang⟩
    throw (if shared then "invalid exception metadata or destructor handle in shared library"
      else "invalid exception metadata or destructor handle in TLS executable")
  throw (if shared then "invalid shared library entry or fields" else "invalid startup or executable TLS field")

def link (x : Image) : Except String ByteArray := do
  let some b := x.consumer.layout.build | throw "invalid TLS executable layout"
  let _ ← audit x b
  return b

end LinkReference.Dynamic.TlsStartup
