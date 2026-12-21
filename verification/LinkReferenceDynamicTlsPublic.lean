import LinkReferenceDynamicTlsLocal

/-! A public TLS definition in a DSO can also be the target of a
named dynamic TLS relocation. Its symbol value is a module offset.
The loader still has to look it up in interposition order. -/
namespace LinkReference.Dynamic.TlsUse.Public
open Relr.Elf Relr.Mapping
open Relr.Dynamic (DynSym)
open Relr.Dynamic.Tls (Module)

abbrev ObjectImage := Relr.Dynamic.Mixed.Image

def definitions (o : ObjectImage) :=
  o.raw.filter fun d => d.info%16 == 6 && d.shndx != 0

def header (b : ByteArray) (o : ObjectImage) :=
  number b 32 8 + 56 * o.dir.ss.findIdx (·.kind == 7)

def self (b : ByteArray) (o : ObjectImage) (id delta : Nat) : Module :=
  ⟨b,o.dir.soname,TlsLocal.segment o,number b (header b o+48) 8,id,delta,definitions o⟩

def Defined (x : Image) (b : ByteArray) (o : ObjectImage) (d : DynSym) :=
  let i := symbolIndex x.job d.name
  let s := TlsLocal.segment o
  d.info = 0x16 ∧ d.visibility = 0 ∧ 0 < d.shndx ∧ d.shndx < 0xff00 ∧
  o.raw[i]? = some d ∧ o.ver.entries[i]? = some none ∧
    ∃ e ∈ x.job.exports, e.name = d.name ∧ e.kind = 6 ∧ e.size > 0 ∧
      d.value+e.size ≤ s.memsz ∧
      ∃ a ∈ o.dir.ts.lookup 6, ∃ off ∈ mapRange o.dir.ss b.size (a+24*i) 24,
        number b (off+16) 8 = e.size

def Installed (x : Image) (b : ByteArray) (o : ObjectImage) :=
  let m := self b o 0 0
  (definitions o).map DynSym.name =
    (x.job.exports.filter (·.kind == 6)).map (·.name) ∧
  ((definitions o).isEmpty = false →
    o.dir.ss.filter (·.kind == 7) = [m.segment] ∧
    number b (header b o+4) 4 = 4 ∧ number b (header b o+24) 8 = m.segment.vaddr ∧
    m.segment.vaddr = tlsBase x.layout.spots ∧
    0 < m.align ∧ m.align = 2^m.align.log2 ∧
    m.segment.vaddr % m.align = 0 ∧ m.segment.offset % m.align = 0 ∧
    m.segment.filesz ≤ m.segment.memsz ∧
    (m.segment.filesz = 0 ∨
      mapRange o.dir.ss b.size m.segment.vaddr m.segment.filesz = some m.segment.offset) ∧
    ∀ d ∈ definitions o, Defined x b o d)

instance (x b o d) : Decidable (Defined x b o d) := by
  unfold Defined
  infer_instance

instance (x b o) : Decidable (Installed x b o) := by
  unfold Installed
  infer_instance

end LinkReference.Dynamic.TlsUse.Public
