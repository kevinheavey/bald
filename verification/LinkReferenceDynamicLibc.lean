import LinkReferenceDynamicGcHelpers

/-! The thread pointer of a glibc process, relative to its TLS block. -/
namespace LinkReference.Dynamic.Libc
open Relr.Elf
open Relr.Dynamic.PltX86 (disp fits)

def threadPointer (l : Layout) :=
  ((l.phdrs.find? (·.segment.kind == 7)).map fun h =>
    alignTo (h.segment.vaddr+h.segment.memsz) h.align).getD 0

end LinkReference.Dynamic.Libc
