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
  s.flags &&& 0x87 == p.flags &&& 0x87 &&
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
  let mut known := known
  let mut waiting := f.sections.toList.filter fun s => s.flags &&& 0x82 == 0x82
  -- The owner of a record may be in another table. Locate that one first.
  for _ in [0:waiting.length] do
    let mut later := []
    for s in waiting do
      let name ← nameAt b names (number b (header b s) 4)
      let lo := address b s
      let align := max 1 (number b (header b s + 48) 8)
      let members := inputs.filter fun p =>
        if j.options.script.isSome then (known.lookup p.block.id).any fun a =>
          lo ≤ a && a+p.size ≤ lo+s.size
        else p.name == name && p.flags &&& outputMask == s.flags &&& outputMask &&
          p.zeroFill == (s.kind == 8)
      need (!members.isEmpty && (s.kind == 1 || s.kind == 8) && maxAlignment % align == 0 && lo % align == 0 &&
        (s.kind == 8 || mapRange ps b.size lo s.size == some s.start)) "invalid link-order section header"
      if members.any fun p => p.block.linkOrder.any fun id => (known.lookup id).isNone then
        later := s :: later
        continue
      -- A record without an owner has no required position. GNU ld puts
      -- these first, and LLD puts them last.
      let front := members.any fun p => p.block.linkOrder.isNone && known.lookup p.block.id == some lo
      let mut records := []
      for p in members do
        need (align ≥ p.alignment && p.flags &&& outputMask == s.flags &&& outputMask)
          "incompatible link-order flags or alignment"
        match p.block.linkOrder with
        | none => records := (p,if front then 0 else 2^64,true) :: records
        | some id =>
          let some owner := j.parts.find? (·.block.id == id) | throw "discarded link-order owner"
          let some a := known.lookup id | throw "unlocated link-order owner"
          records := (p,a,f.sections[s.link]?.any fun dest => owns b ps dest owner a) :: records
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
        known := (id,addr) :: known
        next := addr + p.size
      need (if j.options.script.isSome then next ≤ lo+s.size else next == lo+s.size)
        "invalid link-order extent"
    waiting := later.reverse
  need waiting.isEmpty "unlocated link-order owner"
  need (inputs.all fun p => (bases.lookup p.block.id).isSome) "missing link-order section"
  return known

end LinkObjects.OrderAudit
