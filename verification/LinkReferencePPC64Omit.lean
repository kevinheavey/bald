import LinkReferencePPC64Infer

/-! GNU ld may delete the last TOC pointer when all its users have
become direct address pairs. Keep the base witnessed by the load
headers so every reference to .TOC. is still checked. -/
namespace LinkReference.Arch.Infer.PowerOmit
open LinkObjects LinkPlan LinkObjects.Hints Relr.Elf PPC64

def emptyLoad (b : ByteArray) (addr : Nat) :=
  (loads b).any fun h =>
    h.flags == 6 && h.segment.kind == 1 && h.segment.vaddr == addr &&
    h.segment.filesz == 0 && h.segment.memsz == 0

/-- Only bypass creates a width-four TOC16_LO row. Every user of the
single slot must have been rewritten before considering its deletion. -/
def eligible (p : InputPlan) (t : Part) : Bool :=
  t.size == 8 && t.flags == 3 && !t.zeroFill && !t.block.retain && t.labels.isEmpty &&
    t.block.sites.isEmpty && (p.rows.filter (·.owner == t.block.id)).length == 1 &&
    p.rows.any (fun r => r.owner == t.block.id && r.code == 38 && r.offset == 0 && r.width == 8) &&
    p.rows.any (fun r => r.code == 48 && r.width == 4) &&
    p.rows.all fun r => !(r.winner p.job).any (·.sectionId == t.block.id)

/-- When the last TOC pointer disappears, GNU ld can leave an empty
GOT at the end of an initialized RELRO load. With no input table the
TOC can instead round the load start down to a 256-byte boundary.
Require a complete input contribution and both program headers at
precisely this extent. -/
def relroAnchor (v : View) (j : Job) (addr : Nat) (after : Bool) :=
  addr % 256 == 0 && j.parts.any fun t =>
    (t.name == LinkReserved.ascii ".data.rel.ro" ||
      (LinkReserved.ascii ".data.rel.ro.").isPrefixOf t.name) &&
    partPermissions t == 6 && !t.zeroFill && t.size > 0 &&
    (loads v.file).any fun h =>
      let s := h.segment
      h.flags == 6 && s.kind == 1 && s.filesz == t.size && s.memsz == t.size &&
      v.known.lookup t.block.id == some s.vaddr &&
      (if after then s.vaddr + t.size == addr
       else addr == s.vaddr ||
         ((v.read addr 1).isNone && addr + 8 ≤ s.vaddr && s.vaddr < addr + 256)) &&
      (loads v.file).any fun a =>
        a.flags == 4 && a.segment.kind == 0x6474e552 &&
        a.segment.vaddr == s.vaddr && a.segment.offset == s.offset &&
        a.segment.filesz == t.size && a.segment.memsz == t.size

/-- Drop only the synthetic word and an optional already bypassed table.
Empty contributions retain the dependencies needed by section GC. -/
def erase (p : InputPlan) (id : Nat) (table : Option Nat) : InputPlan :=
  let parts := p.job.parts.map fun q =>
    if q.block.id == id || table == some q.block.id then {q with size := 0,block.sites := []}
    else q
  let job := {p.job with parts, source.blocks := parts.map Part.block}
  {p with job,rows := p.rows.filter (fun r => table != some r.owner)}

def reduce (v : View) (p : InputPlan) : InputPlan × Addresses := Id.run do
  let keep := (p,v.known)
  if p.arch.machine != 21 || p.job.options.script.isSome then return keep
  let id := Got.owner p.job
  let some addr := v.known.lookup id | return keep
  let some got := p.job.parts.find? (·.block.id == id) | return keep
  let header : Site := ⟨id,0,.abs64,some tocKey,0,false⟩
  if got.size != 8 || got.name != LinkReserved.ascii ".got" ||
      got.block.sites != [header] then return keep
  match p.job.parts.filter (·.name == LinkReserved.ascii ".toc") with
  | [] =>
    if !relroAnchor v p.job addr false then return keep
    return (erase p id none,v.known)
  | [t] =>
    if (v.read addr 1).isSome then return keep
    if !eligible p t || !(emptyLoad v.file addr || relroAnchor v p.job addr true) then
      return keep
    return (erase p id (some t.block.id),
      (t.block.id,addr) :: v.known.filter (·.1 != t.block.id))
  | _ => return keep

end LinkReference.Arch.Infer.PowerOmit
