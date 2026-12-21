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

def pointers (y : TlsUse.Image) (o : Image) (n : Nat) : Rtti.Pointers where
  relative p v := Record.mk p 8 0 v false ∈ requests y
  absolute p i a := Record.mk p 1 i a false ∈ requests y
  constant p v := number o.src.bytes p 8 = v ∧ Safe y o n p 8

def Personality (y : TlsUse.Image) (o : Image) (e : Exceptions.Expected) :=
  let l := e.language
  l.library ∈ o.dir.needed ∧ ∃ i ∈ List.range o.raw.length,
    o.raw[i]? = some ⟨l.personality,0x12,0,0,0⟩ ∧ o.ver.entries[i]? = some l.version ∧
      ((requests y).filter (·.kind == 1))[e.ordinal]? = some ⟨e.slot,1,i,0,false⟩

instance (y o e) : Decidable (Personality y o e) := by
  unfold Personality
  infer_instance

instance (r : Exceptions.Placed) (t : Exceptions.TypeEntry) (y o b classes) :
    Decidable (t.Checked r b o classes (pointers y o b.size)) := by
  dsimp only [Exceptions.TypeEntry.Checked,Relr.Dynamic.PltX86.fits,pointers]
  infer_instance

def ExceptionFrame (y : TlsUse.Image) (o : Image) (b : ByteArray) (classes : List Rtti.Entry)
    (e : Exceptions.Expected) :=
  y.job.ranges ≠ [] ∧
  Exceptions.Encoded e b (Personality y o e)
    (fun r t => t.Checked r b o classes (pointers y o b.size)) ∧
  Safe y o b.size e.cie 32 ∧
  ∀ r ∈ e.records, Safe y o b.size r.row.fde (21+r.instructions.length) ∧
    Safe y o b.size r.lsda r.payload.length ∧
    ∀ t ∈ r.types, Safe y o b.size (r.typeField t) 4

instance (y o b classes e) : Decidable (ExceptionFrame y o b classes e) := by
  unfold ExceptionFrame Exceptions.Encoded Relr.Dynamic.PltX86.fits
  infer_instance

instance (d : Rtti.Entry) (classes) (y : TlsUse.Image) (b o) :
    Decidable (d.Checked classes y.layout.spots b o (pointers y o b.size)) := by
  dsimp only [Rtti.Entry.Checked,Rtti.Entry.Bases,Rtti.Entry.Sized,pointers]
  infer_instance

instance (y o n p v) : Decidable ((pointers y o n).relative p v) := by
  dsimp only [pointers]
  infer_instance

def Language (y : TlsUse.Image) (o : Image) (b : ByteArray) (es : List Exceptions.Expected)
    (classes : List Rtti.Entry) (handle : Option Nat) :=
  let ps := pointers y o b.size
  (∀ e ∈ es, ExceptionFrame y o b classes e) ∧
  (∀ d ∈ classes, d.Checked classes y.layout.spots b o ps) ∧
  Batch.Handle.Checked handle y.job y.layout.spots b o.raw ps.relative (Safe y o b.size)

instance (y o b es classes handle) : Decidable (Language y o b es classes handle) := by
  dsimp only [Language,Batch.Handle.Checked,Relr.Dynamic.PltX86.fits]
  infer_instance

end LinkReference.Dynamic.TlsStartup
