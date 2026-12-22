import LinkReferenceDynamicGcHelpers

/-! The process entry of a glibc PIE, stated over the fields that every
reader of a dynamic image can supply. -/
namespace LinkReference.Dynamic.Libc
open Relr.Elf
open Relr.Dynamic.PltX86 (disp fits)

def threadPointer (l : Layout) :=
  ((l.phdrs.find? (·.segment.kind == 7)).map fun h =>
    alignTo (h.segment.vaddr+h.segment.memsz) h.align).getD 0

def EntryAt (j : Job) (m : Map) (main : Nat) (b : ByteArray) (needed : List Name)
    (raw : List Relr.Dynamic.DynSym) (versions : Relr.Dynamic.Versions) :=
  let base := addr m ".text"
  number b 24 8 = base ∧
  Relr.Store.read (bytes b) base prologue.length = prologue ∧
  fits main (base+mainPC) ∧
  number b (base+prologue.length) 4 = disp main (base+mainPC) ∧
  bytes b (base+mainPC) = 0xe8 ∧ bytes b (base+call.offset+4) = 0xf4 ∧
  call ∈ j.calls ∧ j.jumps[0]? = some 1 ∧
  needed.head? = some soname ∧
  raw[1]? = some ⟨start.name,0x12,0,0,0⟩ ∧
  versions.entries[1]? = some (some ⟨ascii "GLIBC_2.34",false,some soname⟩) ∧
  raw[j.imports.length+1]? =
    some ⟨ascii "main",0x12,0,index m ".text",main⟩

instance (j m main b deps raw v) : Decidable (EntryAt j m main b deps raw v) := by
  unfold EntryAt fits
  infer_instance

end LinkReference.Dynamic.Libc
