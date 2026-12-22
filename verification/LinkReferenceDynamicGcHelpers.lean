import LinkReferenceDynamicLibcInput

/-! GNU ld can keep hidden weak compiler helpers when the executable
also loads an unwinder exporting the same names. Preserve evidence
from the selected inputs for the comparison. These records do not
contribute to the reference image. -/
namespace LinkReference.Dynamic.GcHelpers
open Relr.Elf Relr.Elf.Objects
open LinkObjects

structure Helper where
  id : Nat
  name : Name
  text : List Nat
  instructions : List Nat

/-- A whole executable section with exactly one regular FDE. A
relocation in the code would require a further reachability check. -/
def extract (i : Nat) (f : Batch.ObjectFile) (s : Objects.Symbol) : Option Helper := do
  guard (s.info == 0x22 && s.other == 2 && s.value == 0 && 0 < s.size && !s.name.isEmpty)
  let a ← f.info.sections[s.sect]?
  let id := s.sect + LinkIndex.stride * i
  guard (a.kind == 1 && a.flags == 6 && a.size == s.size && a.start+a.size ≤ f.data.size &&
    (rowOffsets f.info a).isEmpty && f.parts.any (·.block.id == id))
  let [r] := f.frames.filter (·.code == id) | none
  guard (r.addend == 0 && r.len == a.size)
  return ⟨id,s.name,Relr.Store.read (bytes f.data) a.start a.size,r.instructions⟩

def omitted (files : List Batch.ObjectFile) (marked : List Nat) :=
  (files.indexed.flatMap fun (i,f) => f.info.symbols.toList.filterMap (extract i f)).filter
    fun h => !marked.contains h.id

end LinkReference.Dynamic.GcHelpers
