import LinkReferenceDynamicTlsLanguage

/-! Every PIE that starts through glibc. It can have its own static TLS
block, TLS symbols resolved in direct DSOs, exceptions and copies. Only
offsets into the executable are known at link time. Keep imported words
in the loader's GOT. -/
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
  helpers : List GcHelpers.Helper := []

/-- Everything a startup image may leave to the system loader. The
entry stub and the static Rust personality have imports of their own. -/
def abi (std : Option RustStd.Library) :=
  TlsUse.service :: Libc.start :: Libc.unwindFunctions ++ runtimeImports std

/-- Add the entry stub, then reserve and fill the GOT. Every symbol has
been resolved, so TLS modules and ordinary libraries need no further
distinction here. -/
def finish (loader : Name) (now : Bool) (runpath : Option Name) (output : OutputOptions)
    (std : Option RustStd.Library) (p : Libc.Program) (x : Batch.Input) (direct : List Name)
    (modules : List Relr.Dynamic.Tls.Module) : Except String Image := do
  let us := x.imported
  let (base,offset) ← Libc.withStub loader x now runpath output
  let j := TlsUse.reserve {base with needed := TlsUse.needed direct base} us [] []
  let j ← p.frames (TlsUse.layout us [] []) x j
  let l := TlsUse.layout us [] [] j
  let fs := ExecTls.fields x.tls l.spots (Libc.threadPointer l)
  let j := {j with pieces := j.pieces.map (ExecTls.patch l.spots fs)}
  let (expected,descriptors) ← p.place x l.spots
  return {
    consumer := ⟨j,us,modules,[],[],direct,abi std,TlsUse.place j us [] []⟩
    main := addr l.spots ".text"+offset
    tls := x.tls, exceptions := expected, classes := descriptors
    handle := x.handle, labels := x.labels, helpers := p.helpers}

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
  need (!x.job.indirect) "unsupported indirect TLS dependency"
  need ((!ds.modules.isEmpty || (libs ++ runtime).any languageDependency) && x.job.imports.all fun i =>
      (Libc.start :: boot.functions).contains i || ds.accepts i)
    "expected imports from the runtime and TLS providers"
  finish loader now runpath output std p x ds.direct ds.modules

/-- A program whose dependencies have no TLS template. -/
def ordinary (loader : Name) (objects : List ByteArray) (libs runtime : List InputFile)
    (now : Bool) (runpath : Option Name) (output : OutputOptions := {})
    (std : Option RustStd.Library := none) (live : Option Libc.Program := none) :
    Except String Image := do
  checkPath runpath
  let p ← match live with | some p => pure p | none => Libc.program objects std
  let x ← p.assemble (ascii "<main>") none (some loader) libs runtime p.startup
  need (x.imported.isEmpty) "unresolved TLS import"
  need (x.job.needed.all fun n => !Libc.system std n) "reserved or incompatible application library"
  finish loader now runpath output std p x x.job.needed []

/-- Nothing beyond functions, data and copies. Such a program can also
carry indirect functions and have its symbol publication compared. -/
def Image.plain (x : Image) :=
  x.consumer.sites.isEmpty && x.consumer.modules.isEmpty && x.tls.isEmpty &&
    x.exceptions.isEmpty && x.classes.isEmpty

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

/-- An import that no direct dependency supplies must be one the system
ABI offers, spelled with the same version and provider. Weak imports
can stay unsupplied. -/
def Services (x : TlsUse.Image) :=
  ∀ i ∈ x.job.imports, i.kind = 6 ∨ i.provider ∈ x.direct ∨ i ∈ x.abi ∨
    (i.provider = [] ∧ i.version = none ∧ x.job.weakImports.contains i = true)

instance (x) : Decidable (Services x) := by
  unfold Services
  infer_instance

structure Certificate (x : Image) (b : ByteArray) (shared := false) where
  tls : TlsUse.Certificate x.consumer b
  installed : Installed x b tls.obj shared
  services : Services x.consumer
  language : Language x.consumer tls.obj b x.exceptions x.classes x.handle shared

def audit (x : Image) (b : ByteArray) (shared := false) : Except String (Certificate x b shared) := do
  let c ← TlsUse.audit x.consumer b
  if h : Installed x b c.obj shared then
    if lang : Language x.consumer c.obj b x.exceptions x.classes x.handle shared then
      if abi : Services x.consumer then return ⟨c,h,abi,lang⟩
      throw "import outside the system ABI"
    throw (if shared then "invalid exception metadata or destructor handle in shared library"
      else "invalid exception metadata or destructor handle in TLS executable")
  throw (if shared then "invalid shared library entry or fields" else "invalid startup or executable TLS field")

def link (x : Image) : Except String ByteArray := do
  let some b := x.consumer.layout.build | throw "invalid TLS executable layout"
  let _ ← audit x b
  return b

end LinkReference.Dynamic.TlsStartup
