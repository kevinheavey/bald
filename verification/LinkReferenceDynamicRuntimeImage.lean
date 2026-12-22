import LinkReferenceDynamicRuntimeIndex
import LinkReferenceDynamicIbt
import LinkReferenceDynamicTlsCompareCode

/-! Recover program coordinates afresh for a glibc PIE or a language
DSO. Only ABI names, the selected inputs and sizes come from the source
plan. Load addresses, symbol indices and fixups come from each ELF. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf Relr.Mapping
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record records permission)
open Relr.Dynamic.PltX86 (rip fits disp)
open TlsCompare (initial)
open Relr.Store (read)

/-- A glibc PIE, or with `shared` a library that uses TLS or a
language runtime. -/
structure Input where
  image : TlsStartup.Image
  shared : Bool

def Input.job (y : Input) := y.image.consumer.job
def Input.layout (y : Input) := y.image.consumer.layout

def Input.textBytes (y : Input) :=
  ((y.job.pieces.find? (·.label == ".text")).map (·.content)).getD []

/-- Construct the placement and text index once. The fields used by
every caller carry their exact relationship to the original plan. -/
structure Subject where
  input : Input
  layout : Layout
  code : Array Nat
  placed : layout = input.layout
  original : code = input.textBytes.toArray

namespace Subject

def of (x : TlsStartup.Image) (shared : Bool) : Subject :=
  let y : Input := ⟨x,shared⟩
  ⟨y,y.layout,y.textBytes.toArray,rfl,rfl⟩

def image (x : Subject) := x.input.image
def consumer (x : Subject) := x.image.consumer
def job (x : Subject) := x.input.job

def link (y : Subject) : Except String ByteArray :=
  if y.input.shared then SharedLanguage.link y.image else TlsStartup.link y.image

def labels (y : Subject) := y.image.labels
def tls (y : Subject) := y.image.tls
def imports (y : Subject) := y.consumer.sites
def privateSites (y : Subject) := y.consumer.localSites
def staticSites (y : Subject) := y.consumer.staticSites
def modules (y : Subject) := y.consumer.modules
def exceptions (y : Subject) := y.image.exceptions
def system (y : Subject) (n : Name) := y.consumer.abi.any (·.provider == n)

def text (x : Subject) := addr x.layout.spots ".text"

end Subject

def Row (o : Image) (r : Record) :=
  r.padding = true ∨ (r.offset + width o r < 2^64 ∧
    (r.plt = true → r.kind = 7 ∨ r.kind = 36) ∧
    (if r.kind = 8 then r.index = 0
     else if r.kind = 16 ∧ r.index = 0 then r.addend = 0
     else if (r.kind = 18 ∨ r.kind = 36) ∧ r.index = 0 then
       r.addend < (TlsLocal.segment o).memsz ∧
       (r.kind = 18 → ((o.dir.ts.lookup 30).getD 0).testBit 4 = true)
     else if r.kind = 5 then 0 < r.index ∧ r.index < o.raw.length ∧ 0 < o.size r.index ∧ r.addend = 0
     else 0 < r.index ∧ r.index < o.raw.length ∧
       (r.kind = 1 ∨ ([6,7,16,17,18,36].contains r.kind = true ∧ r.addend = 0))))

def Valid (x : Subject) (o : Image) (rs : List Record) :=
  o.src.elfType = 3 ∧ o.dir.soname = x.job.soname ∧
  (o.dir.needed.filter (!x.system ·)) = (x.job.needed.filter (!x.system ·)) ∧
  o.dir.needed.Nodup ∧ TlsStub.Valid o rs (width o) ∧
  ((o.dir.ts.lookup 0x6ffffffb).getD 0).testBit 27 = x.job.startup.isSome ∧
  (∀ r ∈ rs, Row o r) ∧ rs.Pairwise fun r s =>
    r.offset+width o r ≤ s.offset ∨ s.offset+width o s ≤ r.offset

instance (x o rs) : Decidable (Valid x o rs) := by
  unfold Valid Row
  infer_instance

/-- Read either a static or a dynamic definition. Stripped images can
supply public symbols through the hash-checked dynamic table. -/
def symbols (o : Image) : List Objects.Symbol :=
  let dynamic := o.raw.indexed.map fun (i,s) =>
    Objects.Symbol.mk s.name s.shndx s.info s.visibility s.value (o.size i)
  match Objects.readInfoAs 8 3 o.src.bytes with
  | .ok f => f.symbols.toList ++ dynamic
  | .error _ => dynamic

structure Scan (x : Subject) (b : ByteArray) where
  obj : Image
  rows : List Record
  physical : Relr.Dynamic.Mixed.image (x.job.root b) = .ok obj
  decoded : records obj = .ok rows
  immutable : Relr.Dynamic.immutableLookup obj.src obj.dir obj.raw.length = .ok ()
  valid : Valid x obj rows
  syms : List Objects.Symbol
  decodedSymbols : syms = symbols obj
  protection : Ibt.Compatible x.job b obj rows

def scan (x : Subject) (b : ByteArray) : Except String (Scan x b) := do
  let ⟨o,ho⟩ ← Extended.witness (Relr.Dynamic.Mixed.image (x.job.root b))
  let ⟨rs,hr⟩ ← Extended.witness (records o)
  let ⟨_,hi⟩ ← Extended.witness (Relr.Dynamic.immutableLookup o.src o.dir o.raw.length)
  let ⟨v⟩ ← Extended.require (Valid x o rs) "incompatible runtime image, dependencies or writes"
  let ⟨props⟩ ← Extended.require (Ibt.Compatible x.job b o rs) "different GNU properties or split PLT"
  return ⟨o,rs,ho,hr,hi,v,symbols o,rfl,props⟩

def frameAddresses (o : Image) (size : Nat) :=
  (directory o).toOption.toList.flatMap fun h =>
    (h.rows.filter (·.span.size == size)).map (·.span.start)

def candidates (o : Image) (syms : List Objects.Symbol) (f : RuntimeLabel) :=
  let named := syms.filter fun s => s.name == f.name && s.sect > 0 && s.sect < 0xff00
  if f.inferred then
    -- Keep the input extent, even for the last function in a section.
    -- Another definition cannot occupy part of its body in this image.
    ((named.filter fun s => s.kind == 2 && s.size == 0 &&
      boundary s (s.value+f.size) syms == s.value+f.size).map (·.value)).eraseDups
  else if !named.isEmpty || f.kind != 2 then
    ((named.filter fun s => s.kind == f.kind && s.size == f.size).map (·.value)).eraseDups
  else
    -- A private function may have no surviving symbol at all.
    frameAddresses o f.size

structure Position where
  label : RuntimeLabel
  address : Nat
  deriving DecidableEq

def covers (f : RuntimeLabel) (off n : Nat) :=
  f.label == ".text" && f.kind == 2 && f.offset ≤ off && off+n ≤ f.offset+f.size

def Position.pc (p : Position) (off : Nat) := p.address + (off-p.label.offset)

variable {x : Subject} {b : ByteArray}

structure Schedule (s : Scan x b) where
  cells : List Relr.Dynamic.Runtime.Cell
  widths : (cells.map fun c => (c.site,c.size)).Perm
    (s.rows.map fun r => (r.offset,width s.obj r))

def Schedule.mem {s : Scan x b} (t : Schedule s) (calls : List Relr.Dynamic.Runtime.Call) := Relr.Dynamic.Runtime.loaded (initial s.obj) t.cells calls

end LinkReference.Dynamic.RuntimeCompare
