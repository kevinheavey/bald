import LinkReferenceRiscVRelax

/-! Interior reservations preserve the alignment of every input byte
and never split an instruction, packed literal, relocation or frame.
The target-specific scanner must also check implicit PC-relative edges. -/
namespace LinkReference.Arch.Interior
open LinkObjects LinkPlan Relr.Elf

/-- Scan complete little-endian instructions outside relocation
fields. A halfword relocation or truncated word leaves the scanner
without a complete instruction, so decline the cut in that case. -/
def words (part : Part) (test : Nat → Nat → Bool) : Bool := Id.run do
  let mut start := 0
  let mut bytes := 0
  let mut count := 0
  for s in part.block.sites do
    if s.kind == .literal then
      if count == 0 then start := s.offset
      if start%4 != 0 || s.offset != start+count then return false
      bytes := bytes + s.addend.toNat*256^count
      count := count+1
      if count == 4 then
        if !test (s.offset-3) bytes then return false
        count := 0
        bytes := 0
    else if count != 0 || s.offset%4 != 0 then return false
    else if s.kind == .abs64 && s.key.isNone then
      let w := Literals.unpack s.addend
      if !test s.offset (w%2^32) || !test (s.offset+4) (w/2^32) then return false
    else if s.kind != .abs32 || s.key.isSome || !test s.offset s.addend.toNat then
      return false
  return count == 0

structure Gap where
  owner : Nat
  cut : Nat
  size : Nat

def Gap.move (g : Gap) (owner x : Nat) :=
  if g.owner == owner && g.cut ≤ x then x + g.size else x

def Gap.allowed (g : Gap) (p : InputPlan) (part : Part) :=
  let crosses := fun start width => decide (start < g.cut ∧ g.cut < start + width)
  part.block.id == g.owner && partPermissions part == 5 && !part.zeroFill &&
    0 < g.cut && g.cut < part.size && g.size%max 4 part.alignment == 0 &&
    !part.block.sites.any (fun s => crosses s.offset (if s.kind == .abs64 then 8
      else if s.kind == .abs32 then 4 else 1)) &&
    !p.frames.any (fun f => f.code == g.owner && f.first < g.cut && g.cut ≤ f.stop) &&
    !p.rows.any (fun r => r.owner == g.owner && crosses r.offset r.width) &&
    !(p.rows.flatMap Fixup.terms).any (fun t => (t.winner p.job).any fun d =>
      d.sectionId == g.owner && d.kind != 3 && t.addend != 0 &&
        decide (d.value < g.cut) != decide (↑d.value + t.addend < ↑g.cut))

def Gap.row (g : Gap) (j : Job) (r : Fixup) : Fixup :=
  let move := RiscV.remapTerm j g.move
  let t := move ⟨r.code,r.operand,r.addend⟩
  let addend := if r.code ≥ RiscV.localBase then (g.move (r.islandOwner.getD r.owner) r.addend.toNat : Int) else t.addend
  {r with offset := g.move r.owner r.offset, addend, more := r.more.map move}

def Gap.reserve (g : Gap) (p : InputPlan) (writes : List Site) : ResultOf InputPlan := do
  let placed ← RiscV.remap g.move p.job
  let job ← install placed writes
  let frames := p.frames.map fun f =>
    {f with first := g.move f.code f.first, stop := g.move f.code f.stop}
  return {p with job, frames, rows := p.rows.map (g.row p.job)}

end LinkReference.Arch.Interior
