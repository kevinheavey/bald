import LinkReferenceDynamicLibcObjects
import LinkReferenceDynamicTlsConsumer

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

def prepare (loader : Name) (objects libs : List ByteArray)
    (now : Bool := false) (runpath : Option Name := none)
    (output : OutputOptions := {}) : Except String Image := do
  checkPath runpath
  let ms ← TlsUse.providers libs
  let name := ascii "<main>"
  TlsUse.checkNames name ms
  need (ms.all fun m => !Libc.system none m.name) "reserved TLS dependency"
  let files ← objects.indexed.mapM fun (i,b) => Batch.read objects i b true
  let boot := {Libc.cStartup with functions := Libc.functions ++ TlsUse.bindings ms}
  let x ← Batch.assemble name none (some loader) files [] [] boot
  let us := x.imported
  need (!us.isEmpty && x.job.imports.all (Libc.start :: boot.functions).contains)
    "expected imports from libc and TLS providers"
  let (base,offset) ← Libc.withStub loader x now runpath output
  let j := TlsUse.reserve {base with needed := TlsUse.needed ms base} us
  let j ← FrameIndex.attach (TlsUse.layout us) j (files.flatMap Batch.ObjectFile.frames) x.bases
  let l := TlsUse.layout us j
  let fs := ExecTls.fields x.tls l.spots (Libc.threadPointer l)
  let j := {j with pieces := j.pieces.map (ExecTls.patch l.spots fs)}
  return ⟨⟨j,us,ms⟩,addr l.spots ".text"+offset,x.tls⟩

def Image.fields (x : Image) :=
  let y := x.consumer
  let m := y.layout.spots
  y.job.fields m ++ y.job.fixups.fields m ++ ExecTls.fields x.tls m (Libc.threadPointer y.layout)

def Safe (x : TlsUse.Image) (o : Relr.Dynamic.Mixed.Image) (n p w : Nat) :=
  Relr.Mapping.mapRange o.dir.ss n p w = some p ∧
    ∀ r ∈ TlsUse.requests x, r.offset+TlsUse.width r ≤ p ∨ p+w ≤ r.offset

instance (x o n p w) : Decidable (Safe x o n p w) := by
  unfold Safe
  infer_instance

def Installed (x : Image) (b : ByteArray) (o : Relr.Dynamic.Mixed.Image) :=
  let y := x.consumer
  let m := y.layout.spots
  Libc.EntryAt y.job m x.main b o.dir.needed o.raw o.ver ∧
  LinkLayout.Valid ⟨b.size,x.fields,bytes b⟩ ∧
  ExecTls.Checked x.tls m (Libc.threadPointer y.layout) x.fields (Safe y o b.size) b

instance (x b o) : Decidable (Installed x b o) := by
  unfold Installed
  infer_instance

structure Certificate (x : Image) (b : ByteArray) where
  tls : TlsUse.Certificate x.consumer b
  installed : Installed x b tls.obj

def audit (x : Image) (b : ByteArray) : Except String (Certificate x b) := do
  let c ← TlsUse.audit x.consumer b
  if h : Installed x b c.obj then
    return ⟨c,h⟩
  throw "invalid startup or executable TLS field"

def link (x : Image) : Except String ByteArray := do
  let some b := x.consumer.layout.build | throw "invalid TLS executable layout"
  let _ ← audit x b
  return b

end LinkReference.Dynamic.TlsStartup
