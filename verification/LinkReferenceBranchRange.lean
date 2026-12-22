import LinkReferenceBranchStub
import LinkReferenceLoongArch
import LinkReferencePPC64
import LinkReferenceArchFlow

/-! Guarded range extensions for fixed-width inputs. Keep every original
instruction at its input offset. Recheck the set of direct transfers
after growth, always rebuilding from the original coordinates. -/
namespace LinkReference.Arch.BranchStub
open LinkObjects LinkPlan Relr.Elf

def control (power : Bool) (r : Fixup) :=
  if power then PPC64.control r.code else LoongArch.control r.code

def branch (power : Bool) (delta : Int) :=
  if power then PPC64.branch 10 0x48000000 delta else LoongArch.branch 66 0x50000000 delta

def fits (power : Bool) (j : Job) (r : Fixup) :=
  if power then (PPC64.encode j r).isOk else (LoongArch.encode j r).isOk

/-- ELFv2 reserves the instruction after a TOC call for restoring r2.
Change only an unrelocated NOP, preserving adjacent packed bytes. -/
def restore (p : InputPlan) (part : Part) (off : Nat) : ResultOf Part := do
  let id := part.block.id
  need (off+4 ≤ part.size && !RiscV.alternateEntry p.job p.rows id off &&
    !part.labels.any (fun s => off ≤ s.value && s.value < off+4)) "unsafe PowerPC TOC restore"
  let mut seen := 0
  let mut sites := []
  for s in part.block.sites do
    if s.kind == .abs64 && s.key.isNone && s.offset ≤ off && off+4 ≤ s.offset+8 then
      let bits := Literals.unpack s.addend
      let scale := 256^(off-s.offset)
      need (bits/scale%2^32 == 0x60000000) "expected PowerPC TOC restore NOP"
      sites := {s with addend := LinkLayout.signed64 (bits + 0x88410018*scale)} :: sites
      seen := seen + 4
    else if s.kind == .literal && off ≤ s.offset && s.offset < off+4 then
      let scale := 256^(s.offset-off)
      need (s.addend == ↑(0x60000000/scale%256 : Nat)) "expected PowerPC TOC restore NOP"
      sites := {s with addend := ↑(0xe8410018/scale%256 : Nat)} :: sites
      seen := seen + 1
    else sites := s :: sites
  need (seen == 4) "missing PowerPC TOC restore NOP"
  return {part with block.sites := sites.reverse}

def stub (power : Bool) (j : Job) (r : Fixup) (off : Nat) (forceLong : Bool) :
    ResultOf Fixup := do
  let some d := r.winner j | throw "missing branch stub target"
  let short := {r with
    offset := off, width := 4, code := if power then 10 else 66,
    original := if power then 0x48000000 else 0x50000000, relax := false}
  if !forceLong && (!power || (PPC64.skip j r).isOk) && fits power j short then return short
  -- The indirect sequences clobber ABI scratch registers. A branch
  -- to an interior label must use a register-preserving direct hop.
  let call := if power then r.original%2 == 1
    else if LoongArch.isCall r.code then r.original/2^32%32 == 1
    else r.code == 66 && r.original/2^26 == 21
  need (r.addend == 0 && (call || d.kind == 2)) "long branch requires a function entry"
  let preserve ← if power then do
    pure (!PPC64.noToc r.code && (← PPC64.other j d)/32 == 1)
  else pure false
  need (!preserve || (call && r.code == 10)) "unsafe PowerPC TOC interworking branch"
  return {r with
    offset := off, code := if preserve then save else body,
    width := if preserve then 32 else if power then 28 else 20, relax := false}

def same (a b : Fixup) := a.owner == b.owner && a.offset == b.offset

def place (power : Bool) (p : InputPlan) (requests : List Fixup) (forceLong : Bool) :
    ResultOf InputPlan := do
  let mut parts := []
  let mut rows := []
  for part in p.job.parts do
    let id := part.block.id
    let work := requests.filter (·.owner == id)
    if work.isEmpty then
      parts := part :: parts
      continue
    need (partPermissions part == 5 && !part.zeroFill && part.size%4 == 0)
      "invalid branch stub section"
    let mut next := part.size+4
    let mut edited := part
    for r in work do
      let tail ← stub power p.job r next forceLong
      if tail.code == save then edited ← restore p edited (r.offset+4)
      let src := {r with code := localCode+r.code, operand := none, addend := next, relax := false}
      rows := tail :: src :: rows
      next := next + tail.width
    -- Keep a sequential successor adjacent after growth.
    let edge := (Flow.neighbours p.job).find? fun (a,b) => a.part.block.id == id && Flow.adjacent a b
    let align := (edge.map fun (a,b) => Flow.alignment a b).getD 4
    let stop := next + RiscV.needed (next-part.size) (max 4 align)
    let guardWord ← branch power (stop-part.size : Nat)
    let fill := (List.range ((stop-next)/4)).map fun i => word id (next+4*i) 0
    let sites := word id part.size guardWord :: fill ++ edited.block.sites
    parts := {edited with size := stop, block.sites := sites} :: parts
  let j ← selectParts p.job.source.gc p.job.options .reference p.job.source.input parts.reverse p.job.absolute
  let original := p.rows.filter fun r => !requests.any (same r)
  return {p with job := j, rows := original ++ rows.reverse}

def prepare (p : InputPlan) : ResultOf InputPlan := do
  let power := p.arch.machine == 21
  let controls := p.rows.filter (control power)
  if controls.isEmpty || p.finish.isOk then return p
  let mut q := p
  let mut requests := []
  for _ in [:controls.length] do
    let missed := controls.filter fun r => !requests.any (same r) && !fits power q.job r
    if missed.isEmpty then break
    requests := requests ++ missed
    q ← place power p requests false
    if q.finish.isOk then return q
    if let .ok long := place power p requests true then
      if long.finish.isOk then return long
  return q

end LinkReference.Arch.BranchStub
