import LinkReferencePPC64Infer

/-! GNU ld may delete the last TOC pointer when all its users have
become direct address pairs. Keep the base, identified by a zero-size
writable PT_LOAD, so every reference to .TOC. is still checked. -/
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

def reduce (v : View) (p : InputPlan) : InputPlan × Addresses := Id.run do
  let keep := (p,v.known)
  if p.arch.machine != 21 || p.job.options.script.isSome then return keep
  let id := Got.owner p.job
  let some addr := v.known.lookup id | return keep
  let some got := p.job.parts.find? (·.block.id == id) | return keep
  let header : Site := ⟨id,0,.abs64,some tocKey,0,false⟩
  if got.size != 8 || got.name != LinkReserved.ascii ".got" ||
      got.block.sites != [header] then return keep
  if !emptyLoad v.file addr || (v.read addr 8).isSome then return keep
  let [t] := p.job.parts.filter (·.name == LinkReserved.ascii ".toc") | return keep
  if !eligible p t then return keep
  -- Empty contributions retain the dependencies needed by section GC.
  let parts := p.job.parts.map fun q =>
    if q.block.id == id || q.block.id == t.block.id then {q with size := 0,block.sites := []}
    else q
  let job := {p.job with parts, source.blocks := parts.map Part.block}
  return ({p with job,rows := p.rows.filter (·.owner != t.block.id)},
    (t.block.id,addr) :: v.known.filter (·.1 != t.block.id))

end LinkReference.Arch.Infer.PowerOmit
