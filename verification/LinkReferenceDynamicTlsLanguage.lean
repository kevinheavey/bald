import LinkReferenceDynamicLibcObjects
import LinkReferenceDynamicTlsConsumer

/-! Exception references in a glibc executable with imported TLS.
The mixed reader returns the physical relocation number, dynamic
symbol index and addend. All safety checks use the actual width,
including both words of a descriptor. -/
namespace LinkReference.Dynamic.TlsStartup
open Relr.Elf
open Relr.Dynamic.Runtime (Record)
open Relr.Dynamic.Mixed (Image)
open TlsUse (requests Safe)

/-- A weak RTTI definition in a shared library is preemptible. Keep
its actual dynamic symbol number so interposition still works. -/
def WeakTarget (y : TlsUse.Image) (o : Image) (p v : Nat) :=
  ∃ d ∈ o.raw.indexed, d.2.info = 0x21 ∧ d.2.shndx ≠ 0 ∧ d.2.visibility = 0 ∧
    d.2.value = v ∧ (d.2.name.take 4 = ascii "_ZTI" ∨ d.2.name.take 4 = ascii "_ZTS") ∧
    Record.mk p 1 d.1 0 false ∈ requests y

instance (y o p v) : Decidable (WeakTarget y o p v) := by unfold WeakTarget; infer_instance

def pointers (y : TlsUse.Image) (o : Image) (n : Nat) (shared := false) : Rtti.Pointers where
  relative p v := if shared then
      Record.mk p 8 0 v false ∈ requests y ∨ WeakTarget y o p v
    else Record.mk p 8 0 v false ∈ requests y
  absolute p i a := Record.mk p 1 i a false ∈ requests y
  constant p v := number o.src.bytes p 8 = v ∧ Safe y o n p 8

/-- A statically linked Rust personality is an ordinary function of
this image. Its checked slot is relocated with the image's bias. -/
def LocalPersonality (y : TlsUse.Image) (o : Image) (slot : Nat) :=
  ∃ s ∈ o.raw, s.name = RustStd.personality ∧ s.info = 0x12 ∧ s.visibility = 0 ∧
    0 < s.shndx ∧ s.shndx < 0xff00 ∧ Record.mk slot 8 0 s.value false ∈ requests y ∧
    ∃ p ∈ o.dir.ss.indexed, Relr.Mapping.hit s.value p.2 ∧
      (number o.src.bytes (number o.src.bytes 32 8+p.1*56+4) 4).testBit 0

instance (y o slot) : Decidable (LocalPersonality y o slot) := by
  unfold LocalPersonality
  infer_instance

def ImportedPersonality (y : TlsUse.Image) (o : Image) (e : Exceptions.Expected) :=
  let l := e.language
  l.library ∈ o.dir.needed ∧ ∃ i ∈ List.range o.raw.length,
    o.raw[i]? = some ⟨l.personality,0x12,0,0,0⟩ ∧ o.ver.entries[i]? = some l.version ∧
      ((requests y).filter (·.kind == 1))[e.ordinal]? = some ⟨e.slot,1,i,0,false⟩

instance (y o e) : Decidable (ImportedPersonality y o e) := by
  unfold ImportedPersonality
  infer_instance

def Personality (y : TlsUse.Image) (o : Image) (e : Exceptions.Expected) :=
  if e.language = .staticRust then LocalPersonality y o e.slot else ImportedPersonality y o e

instance (y o e) : Decidable (Personality y o e) := by
  unfold Personality
  infer_instance

instance (r : Exceptions.Placed) (t : Exceptions.TypeEntry) (y o b classes shared) :
    Decidable (t.Checked r b o classes (pointers y o b.size shared)) := by
  dsimp only [Exceptions.TypeEntry.Checked,Relr.Dynamic.PltX86.fits,pointers]
  infer_instance

def ExceptionFrame (y : TlsUse.Image) (o : Image) (b : ByteArray) (classes : List Rtti.Entry)
    (e : Exceptions.Expected) (shared := false) :=
  y.job.ranges ≠ [] ∧
  Exceptions.Encoded e b (Personality y o e)
    (fun r t => t.Checked r b o classes (pointers y o b.size shared)) ∧
  Safe y o b.size e.cie 32 ∧
  ∀ r ∈ e.records, Safe y o b.size r.row.fde (21+r.instructions.length) ∧
    Safe y o b.size r.lsda r.payload.length ∧
    ∀ t ∈ r.types, Safe y o b.size (r.typeField t) 4

instance (y o b classes e shared) : Decidable (ExceptionFrame y o b classes e shared) := by
  unfold ExceptionFrame Exceptions.Encoded Relr.Dynamic.PltX86.fits
  infer_instance

instance (d : Rtti.Entry) (classes) (y : TlsUse.Image) (b o shared) :
    Decidable (d.Checked classes y.layout.spots b o (pointers y o b.size shared)) := by
  dsimp only [Rtti.Entry.Checked,Rtti.Entry.Bases,Rtti.Entry.Sized,pointers]
  infer_instance

instance (y o n p v) : Decidable ((pointers y o n).relative p v) := by
  dsimp only [pointers]
  infer_instance

def Language (y : TlsUse.Image) (o : Image) (b : ByteArray) (es : List Exceptions.Expected)
    (classes : List Rtti.Entry) (handle : Option Nat) (shared := false) :=
  let ps := pointers y o b.size shared
  (∀ e ∈ es, ExceptionFrame y o b classes e shared) ∧
  (∀ d ∈ classes, d.Checked classes y.layout.spots b o ps) ∧
  Batch.Handle.Checked handle y.job y.layout.spots b o.raw (pointers y o b.size).relative (Safe y o b.size)

instance (y o b es classes handle shared) : Decidable (Language y o b es classes handle shared) := by
  dsimp only [Language,Batch.Handle.Checked,Relr.Dynamic.PltX86.fits]
  infer_instance

end LinkReference.Dynamic.TlsStartup
