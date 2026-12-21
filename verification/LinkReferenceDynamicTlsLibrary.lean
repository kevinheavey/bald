import LinkReferenceDynamic
import DynTlsElf

/-! Read TLS storage and exported functions from a direct x86-64
dependency. TLS symbol values are module offsets. Function values are
virtual addresses in executable, file-backed load segments. -/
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
  functions : List Import

def width (r : Record) := if r.kind == 36 then 16 else 8

namespace Dso
open Public (ObjectImage)

def functions (o : ObjectImage) : List Import :=
  (o.raw.filter fun d => d.info == 0x12 && d.shndx != 0).map fun d =>
    ⟨d.name,2,o.dir.soname,none⟩

def helper : DynSym := ⟨resolverName,0x12,0,0,0⟩

def Exported (o : ObjectImage) (i : Nat) (d : DynSym) :=
  d.name ≠ [] ∧ d.name ≠ resolverName ∧ d.visibility = 0 ∧
  0 < d.shndx ∧ d.shndx < 0xff00 ∧ i ∉ o.ver.locals ∧
  o.ver.entries[i]? = some none ∧ 0 < o.size i ∧
    ((d.info = 0x16 ∧ d.value + o.size i ≤ (TlsLocal.segment o).memsz) ∨
     (d.info = 0x12 ∧ Provider.executable o d.value (o.size i) = true))

def Entry (o : ObjectImage) (i : Nat) (d : DynSym) :=
  (d = helper ∧ o.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩) ∧
    i ∉ o.ver.locals) ∨ Exported o i d

/-- A library may use its own named TLS through GD, IE or descriptors.
The only ordinary service in this profile is the glibc GD helper. -/
def Relocation (o : ObjectImage) (rs : List Record) (r : Record) :=
  let s := TlsLocal.segment o
  r.addend = 0 ∧
  (s.filesz = 0 ∨ r.offset + width r ≤ s.vaddr ∨ s.vaddr+s.filesz ≤ r.offset) ∧
  ∃ d ∈ o.raw[r.index]?,
    (d = helper ∧ ((r.kind = 6 ∧ r.plt = false) ∨ (r.kind = 7 ∧ r.plt = true))) ∨
    (d ∈ Public.definitions o ∧
      ((r.kind = 16 ∧ r.plt = false ∧ Record.mk (r.offset+8) 17 r.index 0 false ∈ rs) ∨
       (r.kind = 17 ∧ r.plt = false ∧ 8 ≤ r.offset ∧ Record.mk (r.offset-8) 16 r.index 0 false ∈ rs) ∨
       (r.kind = 18 ∧ r.plt = false ∧ ((o.dir.ts.lookup 30).getD 0).testBit 4 = true) ∨
        r.kind = 36))

def Placement (b : ByteArray) (id delta : Nat) (o : ObjectImage) :=
  let m := Public.self b o id delta
  Public.Template b o ∧ 0 < id ∧ id < 2^64 ∧
  m.segment.memsz ≤ delta ∧ delta < 2^64 ∧ delta % m.align = 0 ∧
  m.defs ≠ [] ∧ functions o ≠ []

def Dependencies (o : ObjectImage) :=
  let gd := o.raw.contains helper
  (o.dir.ss.any (·.kind == 3)) = false ∧
  Relr.Dynamic.validTags 62 true o.dir.ts true = true ∧
  ((o.dir.ts.lookup 0x6ffffffb).getD 0).testBit 27 = false ∧
  (o.dir.ts.all fun t => ![12,13,16,25,26,27,28,32,33].contains t.1) = true ∧
  ((o.dir.ts.lookup 30).getD 0).testBit 1 = false ∧
  o.dir.needed = (if gd then [loader] else []) ∧
  o.ver.requirements = (if gd then [(loader,ascii "GLIBC_2.3")] else []) ∧
  o.ver.definitions = [] ∧ o.ver.weakRequirements = []

def Valid (b : ByteArray) (id delta : Nat) (o : ObjectImage) (rs : List Record) :=
  let gd := o.raw.contains helper
  Placement b id delta o ∧ Dependencies o ∧
  ((o.raw.drop 1).map DynSym.name).Nodup ∧
  (∀ p ∈ o.raw.indexed, (p.1 = 0 ∧ p.2.shndx = 0) ∨ Entry o p.1 p.2) ∧
  (rs.any (·.kind == 16)) = gd ∧ (rs.any fun r => r.kind == 6 || r.kind == 7) = gd ∧
  (∀ r ∈ rs, Relocation o rs r) ∧
  rs.Pairwise (fun r t => r.offset + width r ≤ t.offset ∨ t.offset + width t ≤ r.offset)

instance (o i d) : Decidable (Entry o i d) := by
  unfold Entry Exported
  infer_instance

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
  ⟨Public.self b c.obj id delta,functions c.obj⟩

def read (b : ByteArray) (id delta : Nat) : Except String Supply :=
  match Relr.Dynamic.Tls.provider b id delta with
  | .ok m => .ok ⟨m,[]⟩
  | .error _ => (inspect b id delta).map supply

def Provides (m : Module) :=
  (read m.file m.id m.delta).toOption.map Supply.mod = some m

instance (m) : Decidable (Provides m) := by
  unfold Provides
  infer_instance

end Dso
end TlsUse
end LinkReference.Dynamic
