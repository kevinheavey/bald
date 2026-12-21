import LinkReferenceDynamicTlsLanguage

/-! A glibc PIE can have both its own static TLS block and TLS symbols
resolved in one or more direct DSOs. Only offsets into the executable
are known at link time. Keep imported words in the loader's GOT. -/
namespace LinkReference.Dynamic.TlsStartup
open Relr.Elf Relr.Elf.Objects

def requested (objects : List ByteArray) : Except String Bool := do
  let files ← objects.mapM (readInfoAs 8 1)
  let tls := (files.flatMap (·.symbols.toList)).filter fun s => s.kind == 6 && s.binding != 0
  let (imports,defs) := tls.partition (·.sect == 0)
  return imports.any fun s => !defs.any (·.name == s.name)

structure Image where
  consumer : TlsUse.Image
  main : Nat
  tls : List ExecTls.Use
  exceptions : List Exceptions.Expected
  classes : List Rtti.Entry
  handle : Option Nat

def prepare (loader : Name) (objects libs : List ByteArray)
    (now : Bool := false) (runpath : Option Name := none)
    (output : OutputOptions := {}) (rust : Option ByteArray := none)
    (runtime : List ByteArray := []) : Except String Image := do
  checkPath runpath
  let std ← rust.mapM RustStd.read
  let name := ascii "<main>"
  let ds ← TlsUse.inventory name libs
  need (ds.direct.all fun n => !Libc.system std n) "reserved TLS dependency"
  let p ← Libc.program objects std
  let boot := {p.startup with
    functions := p.startup.functions ++ [TlsUse.service], offers := some ds.offers}
  let x ← Batch.assemble name none (some loader) p.files ds.ordinary runtime boot
  need (!x.job.indirectDependencies && x.job.resolvers.slots.isEmpty &&
    !x.job.exports.any (·.kind == 10)) "unsupported indirect TLS dependency"
  let us := x.imported
  need (!ds.modules.isEmpty && x.job.imports.all fun i =>
      (Libc.start :: boot.functions).contains i || ds.accepts i)
    "expected imports from the runtime and TLS providers"
  let (base,offset) ← Libc.withStub loader x now runpath output
  let j := TlsUse.reserve {base with needed := TlsUse.needed ds.direct base} us []
  let j ← p.frames (TlsUse.layout us []) x j
  let l := TlsUse.layout us [] j
  let fs := ExecTls.fields x.tls l.spots (Libc.threadPointer l)
  let j := {j with pieces := j.pieces.map (ExecTls.patch l.spots fs)}
  let (expected,descriptors) ← p.place x l.spots
  return ⟨⟨j,us,ds.modules,[],ds.direct⟩,addr l.spots ".text"+offset,x.tls,expected,descriptors,x.handle⟩

def Image.fields (x : Image) :=
  let y := x.consumer
  let m := y.layout.spots
  y.job.fields m ++ y.job.fixups.fields m ++ ExecTls.fields x.tls m (Libc.threadPointer y.layout)

def Installed (x : Image) (b : ByteArray) (o : Relr.Dynamic.Mixed.Image) :=
  let y := x.consumer
  let m := y.layout.spots
  Libc.EntryAt y.job m x.main b o.dir.needed o.raw o.ver ∧
  LinkLayout.Valid ⟨b.size,x.fields,bytes b⟩ ∧
  ExecTls.Checked x.tls m (Libc.threadPointer y.layout) x.fields (TlsUse.Safe y o b.size) b

instance (x b o) : Decidable (Installed x b o) := by
  unfold Installed
  infer_instance

structure Certificate (x : Image) (b : ByteArray) where
  tls : TlsUse.Certificate x.consumer b
  installed : Installed x b tls.obj
  language : Language x.consumer tls.obj b x.exceptions x.classes x.handle

def audit (x : Image) (b : ByteArray) : Except String (Certificate x b) := do
  let c ← TlsUse.audit x.consumer b
  if h : Installed x b c.obj then
    if lang : Language x.consumer c.obj b x.exceptions x.classes x.handle then
      return ⟨c,h,lang⟩
    throw "invalid exception metadata or destructor handle in TLS executable"
  throw "invalid startup or executable TLS field"

def link (x : Image) : Except String ByteArray := do
  let some b := x.consumer.layout.build | throw "invalid TLS executable layout"
  let _ ← audit x b
  return b

end LinkReference.Dynamic.TlsStartup
