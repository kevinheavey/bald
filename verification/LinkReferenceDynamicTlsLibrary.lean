import LinkReferenceDynamic
import DynTlsElf
import LinkReferenceDynamicTlsStub
import LinkReferenceDynamicTlsCrt

/-! Read TLS storage and ordinary exports from a direct x86-64
dependency. TLS symbol values are module offsets. Functions and data
are virtual addresses in the library's load segments. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Mapping
open Relr.Dynamic (DynSym)
open Relr.Dynamic.Tls (Module)
open Relr.Dynamic.Runtime (Record records)

namespace TlsLocal

def segment (o : Relr.Dynamic.Mixed.Image) : Segment :=
  (o.dir.ss.find? (·.kind == 7)).getD ⟨0,0,0,0,0⟩

end TlsLocal

namespace TlsUse
namespace Public

abbrev ObjectImage := Relr.Dynamic.Mixed.Image

def definitions (o : ObjectImage) :=
  o.raw.filter fun d => d.info%16 == 6 && d.shndx != 0

def header (b : ByteArray) (o : ObjectImage) :=
  number b 32 8 + 56 * o.dir.ss.findIdx (·.kind == 7)

def self (b : ByteArray) (o : ObjectImage) (id delta : Nat) : Module :=
  ⟨b,o.dir.soname,TlsLocal.segment o,number b (header b o+48) 8,id,delta,definitions o⟩

def Template (b : ByteArray) (o : ObjectImage) :=
  let m := self b o 0 0
  o.dir.ss.filter (·.kind == 7) = [m.segment] ∧
    number b (header b o+4) 4 = 4 ∧ number b (header b o+24) 8 = m.segment.vaddr ∧
    0 < m.align ∧ m.align = 2^m.align.log2 ∧
    m.segment.vaddr % m.align = 0 ∧ m.segment.offset % m.align = 0 ∧
    m.segment.filesz ≤ m.segment.memsz ∧
    (m.segment.filesz = 0 ∨
      mapRange o.dir.ss b.size m.segment.vaddr m.segment.filesz = some m.segment.offset)

instance (b o) : Decidable (Template b o) := by
  unfold Template
  infer_instance

end Public

structure Supply where
  mod : Module
  image : Option Public.ObjectImage

def width (r : Record) := if r.kind == 36 then 16 else 8

namespace Dso
open Public (ObjectImage)

def ordinary (o : ObjectImage) : List Import :=
  (o.raw.filter fun d => d.info%16 != 6 && d.shndx != 0).map fun d =>
    ⟨d.name,d.info%16,o.dir.soname,none⟩

def helper : DynSym := ⟨resolverName,0x12,0,0,0⟩

def Exported (o : ObjectImage) (i : Nat) (d : DynSym) :=
  d.name ≠ [] ∧ d.name ≠ resolverName ∧ d.visibility = 0 ∧
  0 < d.shndx ∧ d.shndx < 0xff00 ∧ i ∉ o.ver.locals ∧
  o.ver.entries[i]? = some none ∧ 0 < o.size i ∧
    ((d.info = 0x16 ∧ d.value + o.size i ≤ (TlsLocal.segment o).memsz) ∨
     ((d.info = 0x12 ∨ d.info = 0x22) ∧ Provider.executable o d.value (o.size i) = true) ∨
     ((d.info = 0x11 ∨ d.info = 0x21) ∧ Relr.Dynamic.Runtime.holds o d.value (o.size i) = true))

/-- The scope check separately establishes an exact ABI entry or a
resolved application definition for each ordinary import. -/
def Entry (o : ObjectImage) (i : Nat) (d : DynSym) :=
  (d.shndx = 0 ∧ d.visibility = 0 ∧ d.value = 0 ∧ d.name ≠ [] ∧
    (((d.info = 0x11 ∨ d.info = 0x12) ∧ i ∉ o.ver.locals) ∨ TlsCrt.hook o i d = true) ∧
    o.size i = 0 ∧
    (d.name = resolverName → d = helper ∧
      o.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩))) ∨ Exported o i d

def localTuple (r : Record) := r.kind == 16 && r.index == 0

def extent (r : Record) := if localTuple r then 16 else width r

def Ordinary (o : ObjectImage) (r : Record) (d : DynSym) :=
  if d.shndx = 0 ∧ d.info / 16 = 2 then
    TlsCrt.hook o r.index d = true ∧ r.addend = 0 ∧
    (r.kind = 6 ∨ (r.kind = 7 ∧ r.plt = true ∧ d.name = TlsCrt.finalize))
  else
  (d.info % 16 = 1 ∨ d.info % 16 = 2) ∧
  ((r.kind = 6 ∧ r.addend = 0) ∨
   (r.kind = 7 ∧ r.plt = true ∧ d.info % 16 = 2 ∧ r.addend = 0) ∨
   (r.kind = 1 ∧ d.name ≠ resolverName ∧
     (r.addend = 0 ∨ (d.info % 16 = 1 ∧
       ((d.shndx ≠ 0 ∧ r.addend ≤ o.size r.index) ∨
        (d.shndx = 0 ∧ (ascii "_ZTV").isPrefixOf d.name = true ∧ r.addend = 16))))))

/-- A private TLSLD or TLSGD tuple holds a fixed module offset beside
its DTPMOD word. An IE word or descriptor with symbol zero carries
its module offset in the addend. The full slot belongs to one row. -/
def Relocation (o : ObjectImage) (rs : List Record) (r : Record) :=
  let s := TlsLocal.segment o
  (r.plt = false ∨ r.kind = 7 ∨ r.kind = 36) ∧
  (s.filesz = 0 ∨ r.offset + extent r ≤ s.vaddr ∨ s.vaddr+s.filesz ≤ r.offset) ∧
  ((localTuple r = true ∧ r.addend = 0 ∧ Relr.Dynamic.Runtime.permission o r.offset 16 1 = true ∧
      peek 8 (Relr.Dynamic.memory o.src o.dir) (r.offset+8) < s.memsz) ∨
    (r.index = 0 ∧ r.addend < s.memsz ∧
      ((r.kind = 18 ∧ ((o.dir.ts.lookup 30).getD 0).testBit 4 = true) ∨ r.kind = 36)) ∨
    (r.kind = 8 ∧ r.index = 0 ∧ Relr.Dynamic.Runtime.holds o r.addend 0 = true) ∨
    (r.index > 0 ∧ ∃ d ∈ o.raw[r.index]?,
      Ordinary o r d ∨
      (d ∈ Public.definitions o ∧ r.addend = 0 ∧
        ((r.kind = 16 ∧ Record.mk (r.offset+8) 17 r.index 0 false ∈ rs) ∨
         (r.kind = 17 ∧ 8 ≤ r.offset ∧ Record.mk (r.offset-8) 16 r.index 0 false ∈ rs) ∨
         (r.kind = 18 ∧ ((o.dir.ts.lookup 30).getD 0).testBit 4 = true) ∨ r.kind = 36))))

def Placement (b : ByteArray) (id delta : Nat) (o : ObjectImage) :=
  let m := Public.self b o id delta
  Public.Template b o ∧ 0 < id ∧ id < 2^64 ∧
  m.segment.memsz ≤ delta ∧ delta < 2^64 ∧ delta % m.align = 0 ∧
  0 < m.segment.memsz ∧ ordinary o ≠ []

def Dependencies (o : ObjectImage) (rs : List Record) :=
  let gd := o.raw.contains helper
  (o.dir.ss.any (·.kind == 3)) = false ∧
  TlsStub.Valid o rs extent ∧
  ((o.dir.ts.lookup 0x6ffffffb).getD 0).testBit 27 = false ∧
  o.dir.ts.lookup 16 = none ∧ TlsCrt.Valid o rs ∧
  ((o.dir.ts.lookup 30).getD 0).testBit 1 = false ∧
  o.dir.needed.Nodup ∧ o.dir.needed.contains loader = gd ∧
  o.ver.requirements.contains (loader,ascii "GLIBC_2.3") = gd ∧
  o.ver.definitions = []

def Valid (b : ByteArray) (id delta : Nat) (o : ObjectImage) (rs : List Record) :=
  let gd := o.raw.contains helper
  Placement b id delta o ∧ Dependencies o rs ∧
  ((o.raw.drop 1).map DynSym.name).Nodup ∧
  (∀ p ∈ o.raw.indexed, (p.1 = 0 ∧ p.2.shndx = 0) ∨ Entry o p.1 p.2) ∧
  -- GNU ld can relax the last GD pair to IE while retaining the
  -- versioned resolver slot and interpreter dependency.
  ((rs.any (·.kind == 16)) = gd ∨ (gd = true ∧ rs.any (·.kind == 18) = true)) ∧
  (rs.any fun r =>
    (r.kind == 6 || r.kind == 7) && o.raw[r.index]? == some helper) = gd ∧
  (∀ r ∈ rs, Relocation o rs r) ∧
  rs.Pairwise (fun r t => r.offset + extent r ≤ t.offset ∨ t.offset + extent t ≤ r.offset)

instance (o i d) : Decidable (Entry o i d) := by
  unfold Entry Exported
  infer_instance

instance (o r d) : Decidable (Ordinary o r d) := by
  unfold Ordinary
  split <;> infer_instance

instance (o rs r) : Decidable (Relocation o rs r) := by
  unfold Relocation
  infer_instance

instance (b id delta o rs) : Decidable (Valid b id delta o rs) := by
  unfold Valid Placement Dependencies
  infer_instance

structure Certificate (b : ByteArray) (id delta : Nat) where
  obj : ObjectImage
  rows : List Record
  decoded : Relr.Dynamic.Mixed.image ⟨b,0,none⟩ = .ok obj
  protectedLookup : Relr.Dynamic.immutableLookup obj.src obj.dir obj.raw.length = .ok ()
  relocated : records obj = .ok rows
  valid : Valid b id delta obj rows

def inspect (b : ByteArray) (id delta : Nat) : Except String (Certificate b id delta) := do
  match h : Relr.Dynamic.Mixed.image ⟨b,0,none⟩ with
  | .error e => throw e
  | .ok o =>
    match ro : Relr.Dynamic.immutableLookup o.src o.dir o.raw.length with
    | .error e => throw e
    | .ok () =>
      match rel : records o with
      | .error e => throw e
      | .ok rs =>
        if ok : Valid b id delta o rs then
          return ⟨o,rs,h,ro,rel,ok⟩
        throw "invalid TLS library exports, dependencies or relocations"

def supply {b id delta} (c : Certificate b id delta) : Supply :=
  ⟨Public.self b c.obj id delta,some c.obj⟩

def read (b : ByteArray) (id delta : Nat) : Except String Supply :=
  match Relr.Dynamic.Tls.provider b id delta with
  | .ok m => .ok ⟨m,none⟩
  | .error _ => (inspect b id delta).map supply

def Provides (m : Module) :=
  (read m.file m.id m.delta).toOption.map Supply.mod = some m

instance (m) : Decidable (Provides m) := by
  unfold Provides
  infer_instance

end Dso

def Supply.ordinary (s : Supply) := s.image.toList.flatMap Dso.ordinary

end TlsUse
end LinkReference.Dynamic
