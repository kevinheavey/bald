import LinkReferenceDynamicRuntimeIndex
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

inductive Input where
  | executable (x : Libc.Image)
  | mixed (x : TlsStartup.Image) (shared : Bool)

def Input.job : Input → Job
  | .executable x => x.job
  | .mixed x _ => x.consumer.job

def Input.layout : Input → Layout
  | .executable x => x.layout
  | .mixed x _ => x.consumer.layout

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

def ofInput (y : Input) : Subject := ⟨y,y.layout,y.textBytes.toArray,rfl,rfl⟩
def executable (x : Libc.Image) := ofInput (.executable x)
def mixed (x : TlsStartup.Image) (shared : Bool) := ofInput (.mixed x shared)

def job (x : Subject) := x.input.job

def link (y : Subject) : Except String ByteArray :=
  match y.input with
  | .executable x => Libc.link x
  | .mixed x shared => if shared then SharedLanguage.link x else TlsStartup.link x

def labels (y : Subject) : List RuntimeLabel :=
  match y.input with
  | .executable x => x.labels
  | .mixed x _ => x.labels

def tls (y : Subject) : List ExecTls.Use :=
  match y.input with
  | .executable x => x.tls
  | .mixed x _ => x.tls

def imports (y : Subject) : List TlsUse.Use :=
  match y.input with
  | .executable _ => []
  | .mixed x _ => x.consumer.sites

def privateSites (y : Subject) : List TlsLocal.Access :=
  match y.input with
  | .mixed x true => x.consumer.localSites
  | _ => []

def modules (y : Subject) : List Relr.Dynamic.Tls.Module :=
  match y.input with
  | .executable _ => []
  | .mixed x _ => x.consumer.modules

def exceptions (y : Subject) : List Exceptions.Expected :=
  match y.input with
  | .executable x => x.exceptions
  | .mixed x _ => x.exceptions

def system (y : Subject) : Name → Bool :=
  match y.input with
  | .executable x => fun n => Libc.system x.rust n || n == TlsUse.loader
  | .mixed x _ => fun n => x.consumer.abi.any (·.provider == n)

def text (x : Subject) := addr x.layout.spots ".text"

end Subject

def width (o : Image) (r : Record) :=
  if r.padding then 0 else if r.kind == 5 then o.size r.index else TlsUse.width r

def Stable (o : Image) (rs : List Record) (p n : Nat) :=
  ∀ r ∈ rs, r.offset + width o r ≤ p ∨ p+n ≤ r.offset

def Mapped (o : Image) (rs : List Record) (p n : Nat) :=
  p+n < 2^64 ∧ (mapRange o.dir.ss o.src.bytes.size p n).isSome = true ∧ Stable o rs p n

def Code (o : Image) (rs : List Record) (p n : Nat) :=
  permission o p n 0 = true ∧ permission o p n 1 = false ∧ Mapped o rs p n

instance (o rs p n) : Decidable (Stable o rs p n) := by unfold Stable; infer_instance
instance (o rs p n) : Decidable (Mapped o rs p n) := by unfold Mapped; infer_instance
instance (o rs p n) : Decidable (Code o rs p n) := by unfold Code; infer_instance

def Row (o : Image) (r : Record) :=
  r.padding = true ∨ (r.offset + width o r < 2^64 ∧
    (r.plt = true → r.kind = 7 ∨ r.kind = 36) ∧
    (if r.kind = 8 then r.index = 0
     else if r.kind = 16 ∧ r.index = 0 then r.addend = 0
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

def scan (x : Subject) (b : ByteArray) : Except String (Scan x b) := do
  let ⟨o,ho⟩ ← Extended.witness (Relr.Dynamic.Mixed.image (x.job.root b))
  let ⟨rs,hr⟩ ← Extended.witness (records o)
  let ⟨_,hi⟩ ← Extended.witness (Relr.Dynamic.immutableLookup o.src o.dir o.raw.length)
  let ⟨v⟩ ← Extended.require (Valid x o rs) "incompatible runtime image, dependencies or writes"
  return ⟨o,rs,ho,hr,hi,v,symbols o,rfl⟩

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
