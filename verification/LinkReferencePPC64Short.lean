import LinkReferencePPC64Setup

/-! GNU ld can replace ADDIS/ADDI by NOP/ADDI when the whole TOC
displacement fits a signed halfword. Check the two original operands
and the scheduled instructions, then re-encode the signed relocation. -/
namespace LinkReference.Arch.Infer.PowerShort
open LinkObjects LinkPlan Relr.Elf PPC64

def nop := 0x60000000

def reg (hi : Fixup) := hi.original / 2^21 % 32

def high (rd : Nat) := 0x3c02 + rd*32
def low (rd base : Nat) := 0x3800 + rd*32 + base

/-- Allow a non-updating store to the stack or a load of an unrelated
constant. Neither instruction uses the result of the ADDIS or changes r2. -/
def independent (rd w : Nat) :=
  let r := w / 2^21 % 32
  let base := w / 65536 % 32
  let op := w / 2^26
  w == nop || (r != rd && ((op == 62 && base == 1 && w%4 == 0) ||
    (op == 14 && base == 0 && r != 2)))

def lowFor (hi lo : Fixup) :=
  lo.owner == hi.owner && lo.code == 48 && lo.width == 2 && lo.key == hi.key &&
  lo.addend == hi.addend && hi.offset < lo.offset && lo.offset % 4 == 0

def closed (p : InputPlan) (code : Part) (hi lo : Fixup) :=
  let interior := fun (x : Int) => decide (↑hi.offset < x ∧ x ≤ ↑lo.offset)
  !code.labels.any (fun s => interior s.value) &&
    !p.rows.any (fun r =>
      (r.owner == hi.owner && hi.offset < r.offset && r.offset < lo.offset) ||
      (r.winner p.job).any fun d =>
        d.sectionId == hi.owner && interior (↑d.value + r.addend))

/-- Each original instruction has one consumer. Reject another entry
into the sequence or a relocated word between the instructions. -/
def observe (v : View) (p : InputPlan) (hi : Fixup) : Option Fixup := do
  let rd := reg hi
  guard (hi.code == 50 && hi.width == 4 && hi.offset%4 == 0 && hi.key.isSome &&
    rd > 2 && hi.original/65536 == high rd)
  let pc ← v.pc hi
  guard (pc%4 == 0 && v.read pc 4 == some nop)
  let [lo] := p.rows.filter (lowFor hi) | none
  let code ← p.job.parts.find? (·.block.id == hi.owner)
  guard (partPermissions code == 5 && closed p code hi lo)
  guard ((half lo.owner (lo.offset+2) (low rd rd)).all fun s =>
    decide (s ∈ code.block.sites))
  let tail ← v.pc lo
  guard ((← v.read tail 4)/65536 == low rd 2)
  guard ((List.range ((lo.offset-hi.offset)/4-1)).all fun i =>
    (v.read (pc+4+i*4) 4).any (independent rd))
  return lo

/-- The new NOP is a checked constant. Only the RA field changes in
the low instruction. TOC16 checks the signed range as well as the bits. -/
def shape (v : View) (p : InputPlan) : InputPlan := Id.run do
  if p.arch.machine != 21 then return p
  let pairs := p.rows.filterMap fun hi => (observe v p hi).map (hi,·)
  if pairs.isEmpty then return p
  let rows := p.rows.filterMap fun r =>
    if pairs.any (fun (hi,_) => hi.owner == r.owner && hi.offset == r.offset) then none
    else if pairs.any (fun (_,lo) => lo.owner == r.owner && lo.offset == r.offset)
    then some {r with code := 47} else some r
  let parts := p.job.parts.map fun q =>
    let localPairs := pairs.filter (fun (hi,_) => hi.owner == q.block.id)
    let heads := localPairs.map fun (hi,_) => word hi.owner hi.offset nop
    let sites := q.block.sites.map fun s =>
      match localPairs.find? (fun (_,lo) => s.offset == lo.offset+2) with
      | some (hi,_) => {s with addend := (low (reg hi) 2)%256}
      | none => s
    {q with block.sites := sites ++ heads}
  return {p with rows,job := {p.job with parts,source.blocks := parts.map Part.block}}

end LinkReference.Arch.Infer.PowerShort
