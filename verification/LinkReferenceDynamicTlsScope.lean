import LinkReferenceDynamicTlsBatch
import LinkReferenceDynamicCopy

/-! A direct dependency need not have a PT_TLS. Reopen all ordinary
providers, including runtime-only files, together with the actual TLS
providers. Follow the application's dependency queue, then use the
decoded hash chains and versions for both kinds of imports. -/
namespace LinkReference.Dynamic.TlsUse.Dependencies
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Runtime (Entry Record)
abbrev Object := Relr.Dynamic.Mixed.Image

def sources (x : TlsUse.Image) :=
  x.job.libraries ++ x.modules.indexed.map fun (i,m) =>
    Source.mk m.file ((x.job.libraries.length+i+1)*2^32) none

def names (x : TlsUse.Image) := x.modules.map (·.name)

def system (x : TlsUse.Image) (n : Name) := x.abi.any (·.provider == n)

def node (x : TlsUse.Image) (d : Object) : Node :=
  ⟨d.dir.soname,d.dir.needed.filter (!system x ·)⟩

/-- A runtime-only dependency may refer to a known system ABI. Check
the actual dynamic spelling, type, provider and version before leaving
the word to the interpreter. -/
def external (x : TlsUse.Image) (o : Object) (i : Nat) :=
  o.raw[i]?.any fun s =>
    s.shndx == 0 && s.visibility == 0 && s.value == 0 &&
    x.abi.any fun a =>
      a.name == s.name && s.info == 0x10+a.kind && o.dir.needed.contains a.provider &&
      o.ver.entries[i]? == some (a.version.map fun v => ⟨v,false,some a.provider⟩)

/-- The loader also supplies optional weak runtime hooks. A symbol
at index zero can never name one of these services. -/
def delegated (x : TlsUse.Image) (o : Object) (i : Nat) :=
  i != 0 && (external x o i || ((names x).contains o.dir.soname &&
    o.raw[i]?.any (TlsCrt.hook o i)))

def compatible (x : TlsUse.Image) (os : List Object) (o : Object) :=
  if !o.dir.needed.any (system x) then Runtime.supported os o else
    !system x o.dir.soname &&
    o.ver.requirements.all (fun (n,v) => o.dir.needed.contains n &&
      (if system x n then
        (n == ascii "libc.so.6" && v == ascii "GLIBC_ABI_DT_RELR") ||
        x.abi.any fun a => a.provider == n && a.version == some v
      else os.any fun d => d.dir.soname == n && d.ver.definitions.contains v)) &&
    o.ver.weakRequirements.all (fun (n,_) => o.dir.needed.contains n) &&
    o.ver.entries.indexed.all fun (i,v) =>
      !v.any (fun a => a.provider.any (system x)) || delegated x o i

def resolved (os : List Object) (o : Object) (i : Nat) :=
  (Runtime.atIndex o i).any fun ref =>
    match Runtime.choose false (Runtime.entries os) ref.sym with
    | .ok (some winner) => winner.raw.info % 16 == ref.raw.info % 16
    | _ => false

def supported (x : TlsUse.Image) (os : List Object) (o : Object) :=
  compatible x os o && (!(names x).contains o.dir.soname ||
    o.raw.indexed.all fun (i,d) =>
      i == 0 || d.shndx != 0 || delegated x o i || resolved os o i)

def Correct (x : TlsUse.Image) (files : List Object) :=
  x.job.soname ∉ names x ∧ x.direct.filter (names x).contains = names x ∧
  (files.drop x.job.libraries.length).map (·.dir.soname) = names x ∧
  (∀ m ∈ x.modules, TlsUse.Dso.Provides m) ∧
  (∀ d ∈ files.take x.job.libraries.length,
    d.src.machine = 62 ∧ d.src.elfType = 3 ∧ (d.dir.ss.any (·.kind == 7)) = false ∧
    system x d.dir.soname = false ∧ (readLibrary d.src).toOption.isSome = true)

instance (x files) : Decidable (Correct x files) := by unfold Correct; infer_instance

def Bound (x : TlsUse.Image) (root : Object) (libs : List Object) (k : Nat) (i : Import) :=
  i.provider ∈ x.direct →
    ∃ s ∈ (Runtime.atIndex root (k+1)).toList, s.sym.name = i.name ∧
      s.sym.versionName = i.version ∧ s.sym.defined = false ∧
      ∃ w ∈ Runtime.entries (root::libs),
        search false ((Runtime.entries (root::libs)).map Entry.sym) s.sym = some w.sym ∧
        w.sym.owner = i.provider ∧ w.sym.versionName = i.version ∧ w.raw.info%16 = i.kind

instance (x root libs k i) : Decidable (Bound x root libs k i) := by
  unfold Bound
  infer_instance

def appRow (x : TlsUse.Image) (root : Object) (o : Object) (r : Record) :=
  !r.padding && ![16,17,18,36].contains r.kind &&
    (if o.dir.soname != root.dir.soname then !delegated x o r.index else
      r.index == 0 || r.index > x.job.imports.length ||
      x.job.imports[r.index-1]?.any fun i => x.direct.contains i.provider)

/-- Native TLS and system-ABI writes have separate certificates. Here
check ordinary relocations, including the reverse COPY lookup, in the
same scope that supplied the named TLS imports. -/
def batch (x : TlsUse.Image) (root : Object) (libs : List Object) (o : Object) :
    Except String (List Runtime.Cell) := do
  immutableLookup o.src o.dir o.raw.length
  let rs ← Runtime.records o
  let cs ← (rs.filter (appRow x root o)).mapM
    (Runtime.lowerCell (Extended.config fun _ _ => 0) (root::libs) [] o)
  need (cs.all Extended.ready) "unresolved mixed application call"
  return cs

def dest (x : TlsUse.Image) (s : CopySlot) := addr x.layout.spots ".bss" + s.offset

/-- Resolve a symbol-valued callback in this scope. The winning
definition must be an actual function in a loaded object. Check the
same cell used by the ordinary relocation batch. -/
def Callback (x : TlsUse.Image) (root : Object) (libs : List Object) (o : Object) (r : Record) :=
  let os := root::libs
  appRow x root o r = true ∧
  ∃ ref ∈ Runtime.atIndex o r.index, ref.sym.bindLocal = false ∧ ref.sym.visibility = 0 ∧
  ∃ w ∈ (Runtime.choose false (Runtime.entries os) ref.sym).toOption.join,
    w.raw.info % 16 = 2 ∧ 0 < w.raw.shndx ∧ w.raw.shndx < 0xff00 ∧
    (∃ d ∈ os, w.sym.owner = d.dir.soname ∧ w.sym.addr = d.src.bias+w.raw.value ∧
      TlsCrt.Target d w.raw.value) ∧
    (Runtime.lowerCell (Extended.config fun _ _ => 0) os [] o r).toOption =
      some ⟨o.src.bias+r.offset,.data (Runtime.word w.sym.addr)⟩

instance (x root libs o r) : Decidable (Callback x root libs o r) := by
  unfold Callback TlsCrt.Target
  infer_instance

def callbackBound (x : TlsUse.Image) (root : Object) (libs : List Object) (o : Object) (r : Record) :=
  decide (Callback x root libs o r)

/-- Check callbacks at the load bias assigned to this particular
provider as well as when admitting its original contents. -/
def Callbacks (x : TlsUse.Image) (root : Object) (libs : List Object) :=
  ∀ o ∈ libs, o.dir.soname ∈ names x →
    ∃ rs ∈ (Runtime.records o).toOption, TlsCrt.Valid o rs (callbackBound x root libs o)

instance (x root libs) : Decidable (Callbacks x root libs) := by unfold Callbacks; infer_instance

structure Graph (x : TlsUse.Image) (root : Object) where
  files : List Object
  snapshots : (sources x).mapM Mixed.image = .ok files
  inputs : Correct x files
  order : List Name
  discovery : discover ⟨x.job.soname,x.direct⟩ (files.map (node x)) = .ok order
  libs : List Object
  ordered : libs = Runtime.ordered files order
  exactOrder : (root::libs).map (·.dir.soname) = order
  compatible : libs.all (supported x (root::libs))
  separate : Runtime.separate (root::libs)
  callbacks : Callbacks x root libs

structure Scope (x : TlsUse.Image) (root : Object) extends Graph x root where
  bound : ∀ p ∈ x.job.imports.indexed, Bound x root libs p.1 p.2
  batches : List (List Runtime.Cell)
  lowered : (root::libs).mapM (batch x root libs) = .ok batches
  safe : Runtime.valid batches.flatten
  reserved : Runtime.protects (root::libs) batches.flatten
  copies : ∀ p ∈ x.job.copies.indexed,
    Copies.Actual x.job root libs batches.flatten p.1 p.2 (dest x p.2)

def graph (x : TlsUse.Image) (root : Object) : Except String (Graph x root) := do
  let ⟨files,read⟩ ← Extended.witness ((sources x).mapM Mixed.image)
  let ⟨inputs⟩ ← Extended.require (Correct x files) "incorrect TLS provider order or template"
  let ⟨order,queue⟩ ← Extended.witness
    (discover ⟨x.job.soname,x.direct⟩ (files.map (node x)))
  let libs := Runtime.ordered files order
  let os := root::libs
  let ⟨actual⟩ ← Extended.require (os.map (·.dir.soname) = order) "inconsistent dependency order"
  let ⟨compatible⟩ ← Extended.require
    (libs.all (supported x os))
    "incompatible ordinary TLS dependency"
  let ⟨separate⟩ ← Extended.require (Runtime.separate os) "overlapping dependency loads"
  let ⟨callbacks⟩ ← Extended.require (Callbacks x root libs) "invalid TLS library callbacks"
  return ⟨files,read,inputs,order,queue,libs,rfl,actual,compatible,separate,callbacks⟩

def check (x : TlsUse.Image) (root : Object) : Except String (Scope x root) := do
  let g ← graph x root
  let libs := g.libs
  let os := root::libs
  let ⟨bound⟩ ← Extended.require (∀ p ∈ x.job.imports.indexed, Bound x root libs p.1 p.2)
    "invalid mixed application import"
  let ⟨batches,lowered⟩ ← Extended.witness (os.mapM (batch x root libs))
  let ⟨safe⟩ ← Extended.require (Runtime.valid batches.flatten) "overlapping application writes"
  let ⟨reserved⟩ ← Extended.require (Runtime.protects os batches.flatten) "reserved application slot or protected lazy slot"
  let ⟨copies⟩ ← Extended.require (∀ p ∈ x.job.copies.indexed,
    Copies.Actual x.job root libs batches.flatten p.1 p.2 (dest x p.2))
    "invalid mixed COPY source or destination"
  return ⟨g,bound,batches,lowered,safe,reserved,copies⟩

end LinkReference.Dynamic.TlsUse.Dependencies
