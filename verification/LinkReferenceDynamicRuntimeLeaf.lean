import LinkReferenceDynamicRuntimeTemplate
import LinkReferenceDynamic
import DynTlsElf

/-! Compare a storage-only dependency without manufacturing a caller.
The hash table can enumerate definitions in a different order. Keep
the complete template, ABI alignment and every named object extent. -/
namespace LinkReference.Dynamic.RuntimeCompare.Leaf
open Relr.Elf
open Relr.Dynamic.Tls (Module provider lookup)
open Relr.Dynamic.Mixed (Image)

def shape (m : Module) : Template :=
  ⟨m.segment.filesz,m.segment.memsz,m.align,Relr.Store.read (bytes m.file) m.segment.offset m.segment.filesz⟩

def Extent (m : Module) (v : Template) :=
  m.segment.filesz = v.filesz ∧ m.segment.memsz = v.size ∧ m.align = v.align ∧
  Relr.Store.read (bytes m.file) m.segment.offset m.segment.filesz = v.data ∧
  v.filesz = v.data.length ∧ v.filesz ≤ v.size

instance (m v) : Decidable (Extent m v) := by unfold Extent; infer_instance

def Exported (m : Module) (o : Image) (e : Export) (off : Nat) :=
  lookup [m] e.name = some ⟨e.name,m.id,m.delta,off⟩ ∧
  ∃ i ∈ m.defs.indexed, i.2.name = e.name ∧ i.2.value = off ∧ o.size (i.1+1) = e.size

instance (m o e off) : Decidable (Exported m o e off) := by unfold Exported; infer_instance

end LinkReference.Dynamic.RuntimeCompare.Leaf
