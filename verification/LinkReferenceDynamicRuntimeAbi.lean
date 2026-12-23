import LinkReferenceDynamicRuntimeImage
import LinkReferenceDynamicRuntimeFields

/-! A file's own copy of a variable that libstdc++ supplies. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record permission)
open Relr.Store (read)
open TlsCompare (initial)

def Copy (o : Image) (rs : List Record) (name : Name) (addr : Nat) :=
  let i := o.raw.findIdx (·.name == name)
  Cxx.imported name = true ∧ Cxx.stdlib ∈ o.dir.needed ∧ 0 < i ∧
  i ∉ o.ver.locals ∧ o.ver.entries[i]? = some (some ⟨Cxx.typeVersion name,false,some Cxx.stdlib⟩) ∧
  o.size i = typeSize name ∧ permission o addr (typeSize name) 1 = true ∧
  (∃ d ∈ o.raw[i]?, d.name = name ∧ (d.info = 0x11 ∨ d.info = 0x21) ∧ d.visibility = 0 ∧
    0 < d.shndx ∧ d.shndx < 0xff00 ∧ d.value = addr) ∧
  Record.mk addr 5 i 0 false ∈ rs

end LinkReference.Dynamic.RuntimeCompare
