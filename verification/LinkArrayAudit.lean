import LinkHints
import LinkArrayOrder

/-! Anonymous function pointer arrays may have no incoming references.
For a full audit use the typed section header as an independent anchor.
Every pointer and all loaded bytes still need to pass verification. -/
namespace LinkObjects.ArrayAudit
open Relr.Elf Relr.Elf.Objects Relr.Mapping

def hints (j : Job) (b : ByteArray) (f : FileInfo) (ps : List Segment)
    (placed : Hints.Addresses) : ResultOf Hints.Addresses := do
  let marked := j.options.hints
  let inputs := j.parts.filter fun p => (LinkArrays.family p.name).isSome
  if inputs.isEmpty then return marked
  let some names := f.sections[sectionNames b]? | throw "missing section names"
  need (names.kind == 3 && names.start + names.size ≤ b.size) "invalid section names"
  let mut bases := marked
  for k in [LinkArrays.Family.preinit,.init,.fini] do
    let members := inputs.filter fun p => LinkArrays.family p.name == some k
    -- Script replay supplies the exact order, including repeated names
    -- and priority overrides. Every address must still fit the typed row.
    let addrOf := fun p : Part => (placed.lookup p.block.id).getD 0
    let parts := if j.options.script.isSome then members.mergeSort (fun a b => addrOf a ≤ addrOf b)
                 else prioritize members
    if parts.isEmpty then continue
    let [s] := f.sections.toList.filter (·.kind == k.kind)
      | throw "missing or split function pointer array"
    let off := number b 40 8 + s.index*64
    let base := number b (off+16) 8
    let align := number b (off+48) 8
    need ((← nameAt b names (number b off 4)) == k.name && s.flags &&& 7 == 3 &&
      (s.stride == 0 || s.stride == 8) && align ≥ 8 && maxAlignment % align == 0 &&
      base % align == 0 && mapRange ps b.size base s.size == some s.start)
      "invalid function pointer array header"
    let mut addr := base
    for p in parts do
      let id := p.block.id
      need ((marked.lookup id).all (· == addr) &&
        (j.options.script.isNone || placed.lookup id == some addr)) "inconsistent function pointer array address"
      bases := (id,addr) :: bases
      addr := addr + p.size
    need (addr == base + s.size) "invalid function pointer array extent"
  return bases

end LinkObjects.ArrayAudit
