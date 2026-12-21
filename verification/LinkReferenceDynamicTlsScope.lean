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

def node (x : TlsUse.Image) (d : Object) : Node :=
  ⟨d.dir.soname,if (names x).contains d.dir.soname then [] else d.dir.needed⟩

def Correct (x : TlsUse.Image) (files : List Object) :=
  x.job.soname ∉ names x ∧ x.direct.filter (names x).contains = names x ∧
  (files.drop x.job.libraries.length).map (·.dir.soname) = names x ∧
  (∀ m ∈ x.modules, TlsUse.Dso.Provides m) ∧
  (∀ d ∈ files.take x.job.libraries.length,
    d.src.machine = 62 ∧ d.src.elfType = 3 ∧ (d.dir.ss.any (·.kind == 7)) = false ∧
    (readLibrary d.src).toOption.isSome = true)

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
    (o.dir.soname != root.dir.soname || r.index == 0 || r.index > x.job.imports.length ||
      x.job.imports[r.index-1]?.any fun i => x.direct.contains i.provider)

/-- Native TLS and system-ABI writes have separate certificates. Here
check ordinary relocations, including the reverse COPY lookup, in the
same scope that supplied the named TLS imports. -/
def batch (x : TlsUse.Image) (root : Object) (libs : List Object) (o : Object) :
    Except String (List Runtime.Cell) := do
  if (names x).contains o.dir.soname then return []
  immutableLookup o.src o.dir o.raw.length
  let rs ← Runtime.records o
  let cs ← (rs.filter (appRow x root o)).mapM
    (Runtime.lowerCell (Extended.config fun _ _ => 0) (root::libs) [] o)
  need (cs.all Extended.ready) "unresolved mixed application call"
  return cs

def dest (x : TlsUse.Image) (s : CopySlot) := addr x.layout.spots ".bss" + s.offset

structure Scope (x : TlsUse.Image) (root : Object) where
  files : List Object
  snapshots : (sources x).mapM Mixed.image = .ok files
  inputs : Correct x files
  order : List Name
  discovery : discover ⟨x.job.soname,x.direct⟩ (files.map (node x)) = .ok order
  libs : List Object
  ordered : libs = Runtime.ordered files order
  exactOrder : (root::libs).map (·.dir.soname) = order
  compatible : libs.all fun o => (names x).contains o.dir.soname || Runtime.supported (root::libs) o
  separate : Runtime.separate (root::libs)
  bound : ∀ p ∈ x.job.imports.indexed, Bound x root libs p.1 p.2
  batches : List (List Runtime.Cell)
  lowered : (root::libs).mapM (batch x root libs) = .ok batches
  safe : Runtime.valid batches.flatten
  reserved : Runtime.protects (root::libs) batches.flatten
  copies : ∀ p ∈ x.job.copies.indexed,
    Copies.Actual x.job root libs batches.flatten p.1 p.2 (dest x p.2)

def check (x : TlsUse.Image) (root : Object) : Except String (Scope x root) := do
  let ⟨files,read⟩ ← Extended.witness ((sources x).mapM Mixed.image)
  let ⟨inputs⟩ ← Extended.require (Correct x files) "incorrect TLS provider order or template"
  let ⟨order,queue⟩ ← Extended.witness
    (discover ⟨x.job.soname,x.direct⟩ (files.map (node x)))
  let libs := Runtime.ordered files order
  let os := root::libs
  let ⟨actual⟩ ← Extended.require (os.map (·.dir.soname) = order) "inconsistent dependency order"
  let ⟨compatible⟩ ← Extended.require
    (libs.all fun o => (names x).contains o.dir.soname || Runtime.supported os o)
    "incompatible ordinary TLS dependency"
  let ⟨separate⟩ ← Extended.require (Runtime.separate os) "overlapping dependency loads"
  let ⟨bound⟩ ← Extended.require (∀ p ∈ x.job.imports.indexed, Bound x root libs p.1 p.2)
    "invalid mixed application import"
  let ⟨batches,lowered⟩ ← Extended.witness (os.mapM (batch x root libs))
  let ⟨safe⟩ ← Extended.require (Runtime.valid batches.flatten) "overlapping application writes"
  let ⟨reserved⟩ ← Extended.require (Runtime.protects os batches.flatten) "reserved application slot"
  let ⟨copies⟩ ← Extended.require (∀ p ∈ x.job.copies.indexed,
    Copies.Actual x.job root libs batches.flatten p.1 p.2 (dest x p.2))
    "invalid mixed COPY source or destination"
  return ⟨files,read,inputs,order,queue,libs,rfl,actual,compatible,separate,bound,batches,lowered,
    safe,reserved,copies⟩

end LinkReference.Dynamic.TlsUse.Dependencies
