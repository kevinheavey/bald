import LinkReferenceDynamicRuntimeEntry
import LinkReferenceDynamicRuntimeScope
import LinkReferenceDynamicRuntimeValues
import LinkReferenceDynamicRuntimeLibrary
import LinkReferenceDynamicRuntimeLibraryTls
import LinkReferenceDynamicRuntimeRoutines

/-! A mixed application can refer to an ordinary function or object
in a library with or without TLS. Identify each request by name and
version, then follow the actual hash search. COPY needs the lookup
that skips the executable and the reverse lookup from the provider. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)

structure Request where
  decl : Import
  copy : Option CopySlot

def requests (x : Subject) :=
  let imps := x.job.imports.filter (ordinary x)
  imps.map (fun a => Request.mk a none) ++ x.job.copies.map (fun c => Request.mk c.source (some c))

def scope (o : Image) (libs : List Image) (r : Request) :=
  Runtime.entries (if r.copy.isSome then libs else o::libs)

/-- The producer may put an object at the start of a page. Its
declared section alignment and the offset within that section give
the required alignment. Keep the conservative page bound if the
producer no longer has section headers. -/
def copyAlign (o : Image) (w : Row) :=
  let b := o.src.bytes
  let table := number b 40 8
  let p := table + 64*w.raw.shndx
  let addr := number b (p+16) 8
  let a := max 1 (number b (p+48) 8)
  if table == 0 then Nat.gcd page w.raw.value
  else if number b 58 2 == 64 && p+64 ≤ b.size && (number b (p+8) 8).testBit 1 &&
      addr ≤ w.raw.value && w.raw.value+w.size ≤ addr+number b (p+32) 8 &&
      a == 2^a.log2 && addr % a == 0 then Nat.gcd a (w.raw.value-addr)
  else 0

def Declared (x : Subject) (o : Image) (rs : List Record) (r : Request)
    (d : Row) :=
  let a := r.decl
  let i := index o a
  0 < i ∧ i ∉ o.ver.locals ∧ a.provider ∈ o.dir.needed ∧
  d.sym.name = a.name ∧ d.sym.versionName = a.version ∧ d.sym.visibility = 0 ∧
  o.ver.entries[i]? = some (a.version.map fun v => ⟨v,false,some a.provider⟩) ∧
  d.sym.defined = r.copy.isSome ∧
  if let some c := r.copy then
    a = c.source ∧ a.kind = 1 ∧ d.raw.info = c.info ∧ d.size = c.size ∧ 0 < c.size ∧
    d.sym.addr = d.raw.value ∧
    Copies.Reservation o d.sym.addr c.size ∧ Record.mk d.sym.addr 5 i 0 false ∈ rs
  else
    d.raw.value = 0 ∧ d.raw.info = (if a ∈ x.job.weakImports then 0x20 else 0x10)+a.kind ∧
    ∃ row ∈ rs, row.index = i ∧
      (row.kind = 1 ∨ row.kind = 6 ∨ (row.kind = 7 ∧ a.kind = 2))

instance (x o rs r d) : Decidable (Declared x o rs r d) := by
  unfold Declared
  cases r.copy <;> infer_instance

def Resolved (x : Subject) (o : Image) (libs : List Image) (r : Request) (d w : Row) :=
  search false ((scope o libs r).map Runtime.Entry.sym) d.sym = some w.sym ∧
  Copies.key w = r.decl ∧ w.sym.defined = true ∧ w.raw.shndx < 0xff00 ∧
  if let some c := r.copy then
    w.sym.visibility = 0 ∧ w.size = c.size ∧ w.raw.info = c.info ∧
    Copies.SourceRange libs w c.size ∧
    (∃ lib ∈ libs, lib.dir.soname = w.sym.owner ∧ 0 < copyAlign lib w ∧
      d.sym.addr % copyAlign lib w = 0) ∧
    search false ((Runtime.entries (o::libs)).map Runtime.Entry.sym) w.sym = some d.sym ∧
    Copies.Aliases x.job c d.sym.addr o (Runtime.entries libs) (Runtime.entries (o::libs)) w
  else True

instance (x o libs r d w) : Decidable (Resolved x o libs r d w) := by
  unfold Resolved
  cases r.copy <;> infer_instance

/-- Check the actual loader action in the independently assigned
library placements. A lazy JUMP_SLOT must carry the selected plan,
including when a second linker uses a single eager GOT entry. -/
def action (o : Image) (libs : List Image) :=
  Runtime.lowerCell (Extended.config fun _ _ => 0) (o::libs) [] o

def Writes (o : Image) (libs : List Image) (rs : List Record) (r : Request) (d w : Row) :=
  let target := if r.copy.isSome then d.sym.addr else w.sym.addr
  ∀ q ∈ rs, q.index = index o r.decl →
    let loaded := (action o libs q).toOption
    if q.kind = 5 then
      r.copy.isSome = true ∧ q.offset = d.sym.addr ∧
        loaded = some ⟨q.offset,.copy w.sym.addr d.size w.size⟩
    else
      ([1,6,7].contains q.kind = true ∧ (q.kind = 7 → r.decl.kind = 2) ∧
        (loaded = some ⟨q.offset,.data (Runtime.word (target+q.addend))⟩ ∨
         (q.kind = 7 ∧ loaded = some ⟨q.offset,.jump (peek 8 (TlsCompare.initial o) q.offset)
           (some ⟨.direct target,0⟩)⟩)))

instance (o libs rs r d w) : Decidable (Writes o libs rs r d w) := by
  unfold Writes
  infer_instance

variable {x : Subject} {b : ByteArray}

def Assigned (s : Scan x b) (libs : List Image) (cs : List Runtime.Cell) :=
  ∀ r ∈ requests x, ∀ q ∈ s.rows, q.index = index s.obj r.decl →
    ∃ c ∈ cs, (action s.obj libs q).toOption = some c

instance (s : Scan x b) (libs cs) : Decidable (Assigned s libs cs) := by
  unfold Assigned
  infer_instance

def Bound (s : Scan x b) (libs : List Image) (r : Request) (w : Row) :=
  ∃ d ∈ (Runtime.atIndex s.obj (index s.obj r.decl)).toList,
    Declared x s.obj s.rows r d ∧ Writes s.obj libs s.rows r d w ∧ Resolved x s.obj libs r d w

instance (s : Scan x b) (libs r w) : Decidable (Bound s libs r w) := by
  unfold Bound
  infer_instance

def Matches (p : Pair x b) (ls rs : List Image) (r : Request) :=
  ∃ l ∈ scope p.left.obj ls r, Bound p.left ls r l ∧
    ∃ w ∈ scope p.right.obj rs r, Bound p.right rs r w ∧
      (r.decl.kind = 1 → Value ls rs l w)

instance (p : Pair x b) (ls rs r) : Decidable (Matches p ls rs r) := by
  unfold Matches
  infer_instance

structure Agreement (p : Pair x b) where
  inputs : List ByteArray
  other : TlsUse.Image
  supplied : supply x inputs = .ok other
  left : Group (original x) p.left.obj
  right : Group other p.right.obj
  order : left.order = right.order
  edges : left.libs.map (TlsUse.Dependencies.node (original x)) =
    right.libs.map (TlsUse.Dependencies.node other)
  same : ∀ r ∈ requests x, Matches p left.libs right.libs r
  callbacks : Initializers.Same left right
  routines : Routines.Same left right
  properties : Ibt.Same left.libs right.libs
  imports : Library.Covers left right ∧ Library.Covers right left
  privateTls : PrivateTls.Same left.libs right.libs

def check (p : Pair x b) (inputs : List ByteArray) : Except String (Agreement p) := do
  let ⟨other,supplied⟩ ← Extended.witness (supply x inputs)
  let l ← group (original x) p.left.obj
  let r ← group other p.right.obj
  let ⟨order⟩ ← Extended.require (l.order = r.order) "different application dependency order"
  let ⟨same⟩ ← Extended.require (∀ a ∈ requests x, Matches p l.libs r.libs a)
    "different application binding, data or COPY source"
  let ⟨callbacks⟩ ← Extended.require (Initializers.Same l r) "different library callback binding"
  let ⟨routines⟩ ← Extended.require (Routines.Same l r) "different library callback sequence"
  let ⟨properties⟩ ← Extended.require (Ibt.Same l.libs r.libs) "different dependency GNU properties or split PLT"
  let ⟨edges⟩ ← Extended.require (l.libs.map (TlsUse.Dependencies.node (original x)) =
    r.libs.map (TlsUse.Dependencies.node other)) "different application dependency edges"
  let ⟨imports⟩ ← Extended.require (Library.Covers l r ∧ Library.Covers r l)
    "different library import binding"
  let ⟨privateTls⟩ ← Extended.require (PrivateTls.Same l.libs r.libs)
    "different private TLS dependency offsets or template"
  return ⟨inputs,other,supplied,l,r,order,edges,same,callbacks,routines,properties,imports,privateTls⟩

end LinkReference.Dynamic.RuntimeCompare.Application
