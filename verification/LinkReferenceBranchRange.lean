import LinkReferenceBranchInterior

/-! Guarded range extensions for fixed-width inputs. Prefer an edge
that keeps each input together. Try checked interior boundaries if
neither edge works. Recheck direct transfers after growth, always
rebuilding from the original coordinates. -/
namespace LinkReference.Arch.BranchStub
open LinkObjects LinkPlan Relr.Elf

def control (power : Bool) (r : Fixup) :=
  if power then PPC64.control r.code else LoongArch.control r.code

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

/-- A short branch near the start of a large input can miss every
trailing stub. Move its body to the front, retaining a guarded tail
when other callers in the same input still need it. Shift
all its original bytes together, including any TOC restore already
installed, by a multiple of its alignment. -/
def leading (power : Bool) (p q : InputPlan) : ResultOf InputPlan := do
  let missed := q.rows.filter fun r => r.code ≥ localCode && !fits power q.job r
  need (!missed.isEmpty) "no unreachable branch stub"
  let mut sizes := []
  let mut parts := []
  let mut guards := []
  for a in q.job.parts do
    let id := a.block.id
    if !missed.any (·.owner == id) then
      parts := a :: parts
      continue
    let some original := p.job.parts.find? (·.block.id == id) | throw "lost branch input"
    let cut := original.size
    let size := Packing.roundTo (max 4 a.alignment) (a.size-cut)
    let skip ← branch power size
    guards := word id 0 skip :: guards
    sizes := (id,cut,size) :: sizes
    let keep := q.rows.any fun r =>
      r.owner == id && r.code ≥ localCode && r.addend ≥ ↑cut && !missed.any (same r)
    if keep then parts := a :: parts
    else
      let fields := a.block.sites.filter (·.offset < cut)
      parts := {a with size := cut, block.sites := fields} :: parts
  let move := fun id x => x + ((sizes.lookup id).map Prod.snd).getD 0
  let job ← RiscV.remap move {q.job with parts := parts.reverse}
  let job ← install job guards
  let rows := q.rows.map fun r => Id.run do
    let some (cut,size) := sizes.lookup r.owner | return r
    if cut ≤ r.offset && missed.any (fun m => m.owner == r.owner && m.addend == ↑r.offset) then
      return {r with offset := r.offset-cut}
    let addend : Int := if r.code < localCode then r.addend
      else if missed.any (same r) then r.addend-↑cut else r.addend+↑size
    return {r with offset := r.offset+size, addend}
  let frames := q.frames.map fun f =>
    {f with first := move f.code f.first, stop := move f.code f.stop}
  return {q with job,rows,frames}

def reachable (power : Bool) (p q : InputPlan) : Option InputPlan := do
  if q.finish.isOk then return q
  let front ← (leading power p q).toOption
  guard front.finish.isOk
  return front

private def middle (power : Bool) (p : InputPlan) (r : Fixup) (forceLong : Bool) : ResultOf InputPlan := do
  let some part := p.job.parts.find? (·.block.id == r.owner) | throw "missing stub input"
  let dest ← stub power p.job r (r.offset+4) forceLong
  let part ← if dest.code == save then restore p part (r.offset+4) else pure part
  insert power p part r dest

/-- Visit later sites first. Each insertion keeps the original row
indices, so any remaining edge requests can be retrieved in their
new coordinates after the interior edits. -/
def hybrid (power : Bool) (p : InputPlan) (requests : List Fixup) (forceLong : Bool) :
    Option InputPlan := do
  let work := p.rows.indexed.filter fun (_,r) => requests.any (same r)
  let mut q := p
  let mut pending := []
  for (i,_) in work.mergeSort (fun a b => a.2.offset ≥ b.2.offset) do
    let r ← q.rows[i]?
    if let .ok next := middle power q r forceLong then
      q := next
    else pending := i :: pending
  guard (pending.length < work.length)
  if pending.isEmpty then
    guard q.finish.isOk
    return q
  let rest ← pending.mapM (fun i => q.rows[i]?)
  reachable power q (← (place power q rest forceLong).toOption)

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
    if let some out := reachable power p q then return out
    if let .ok long := place power p requests true then
      if let some out := reachable power p long then return out
    if let some out := hybrid power p requests false then return out
    if let some out := hybrid power p requests true then return out
  return q

end LinkReference.Arch.BranchStub
