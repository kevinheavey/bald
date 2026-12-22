import LinkHints
import LinkReferencePacking

/-! A link-order table can be anonymous and have no incoming pointers.
Use the directory for its extent, and the observed addresses of the
associated sections for its order. The byte audit still checks every
entry, including its relocations. -/
namespace LinkObjects.OrderAudit
open Relr.Elf Relr.Elf.Objects Relr.Mapping LinkReference.Packing

private def header (b : ByteArray) (s : Section) := number b 40 8 + 64*s.index
private def address (b : ByteArray) (s : Section) := number b (header b s + 16) 8

private def owns (b : ByteArray) (ps : List Segment) (s : Section) (p : Part) (a : Nat) :=
  let lo := address b s
  s.flags &&& 7 == p.flags &&& 7 && s.flags &&& 0x80 == 0 &&
    s.kind == (if p.zeroFill then 8 else 1) && lo ≤ a && a+p.size ≤ lo+s.size &&
    (p.zeroFill || mapRange ps b.size a p.size == some (s.start + (a-lo)))

/-- GNU ld may keep the association of the first input record. LLVM
and the reference use the first record after sorting. In either case
the linked output must contain the associated contribution. -/
def hints (j : Job) (b : ByteArray) (f : FileInfo) (ps : List Segment)
    (known : Hints.Addresses) : ResultOf Hints.Addresses := do
  let inputs := j.parts.filter isOrderedPart
  if inputs.isEmpty then return known
  let some names := f.sections[sectionNames b]? | throw "missing section names"
  need (names.kind == 3 && names.start + names.size ≤ b.size) "invalid section names"
  let mut bases := []
  for s in f.sections do
    if s.flags &&& 0x82 != 0x82 then continue
    let name ← nameAt b names (number b (header b s) 4)
    let lo := address b s
    let align := max 1 (number b (header b s + 48) 8)
    let members := inputs.filter fun p =>
      if j.options.script.isSome then (known.lookup p.block.id).any fun a =>
        lo ≤ a && a+p.size ≤ lo+s.size
      else p.name == name && p.flags &&& outputMask == s.flags &&& outputMask
    need (!members.isEmpty && s.kind == 1 && maxAlignment % align == 0 && lo % align == 0 &&
      mapRange ps b.size lo s.size == some s.start) "invalid link-order section header"
    let some dest := f.sections[s.link]? | throw "missing link-order target"
    let mut records := []
    for p in members do
      let some id := p.block.linkOrder | throw "missing link-order owner"
      let some owner := j.parts.find? (·.block.id == id) | throw "discarded link-order owner"
      let some a := known.lookup id | throw "unlocated link-order owner"
      need (align ≥ p.alignment && p.flags &&& outputMask == s.flags &&& outputMask)
        "incompatible link-order flags or alignment"
      records := (p,a,owns b ps dest owner a) :: records
    let rows := records.reverse
    let sorted := rows.mergeSort (fun a b => a.2.1 ≤ b.2.1)
    need (rows.head?.any (·.2.2) || sorted.head?.any (·.2.2)) "invalid link-order target"
    let mut next := lo
    for (p,_,_) in sorted do
      let id := p.block.id
      let addr := if j.options.script.isSome then (known.lookup id).getD 0 else start p next
      need (next ≤ addr && addr % max 1 p.alignment == 0 &&
        (known.lookup id).all (· == addr) && (bases.lookup id).isNone)
        "inconsistent link-order placement"
      bases := (id,addr) :: bases
      next := addr + p.size
    need (if j.options.script.isSome then next ≤ lo+s.size else next == lo+s.size)
      "invalid link-order extent"
  need (inputs.all fun p => (bases.lookup p.block.id).isSome) "missing link-order section"
  return bases ++ known

end LinkObjects.OrderAudit
