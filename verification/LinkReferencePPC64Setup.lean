import LinkReferencePPC64
import LinkReferenceArchOffsets

/-! GNU ld can resolve the conventional r12-relative ELFv2 prologue
to an absolute LIS/ADDI pair. With no reserved GOT word it can place
the anchor on the first code or table contribution instead. -/
namespace LinkReference.Arch.Infer.PowerSetup
open LinkObjects LinkPlan LinkResolve Relr.Elf PPC64

private def original (p : Part) (off high : Nat) :=
  decide (⟨p.block.id,off+2,.literal,none,↑(high%256),false⟩ ∈ p.block.sites) &&
  decide (⟨p.block.id,off+3,.literal,none,↑(high/256),false⟩ ∈ p.block.sites)

structure Pair where
  hi : Fixup
  lo : Fixup
  value : Nat

def observe (v : View) (p : InputPlan) (hi : Fixup) : Option Pair := do
  guard (hi.code == 252 && hi.addend == 0 && hi.key == some tocKey)
  let lo ← p.rows.find? fun r =>
    r.owner == hi.owner && r.offset == hi.offset+4 && r.code == 250 &&
      r.addend == 4 && r.key == hi.key
  let code ← p.job.parts.find? (·.block.id == hi.owner)
  guard (partPermissions code == 5 && original code hi.offset 0x3c4c &&
    original code lo.offset 0x3842)
  let pc ← v.pc hi
  let a ← v.read pc 4
  let b ← v.read (pc+4) 4
  guard (a/65536 == 0x3c40 && b/65536 == 0x3842)
  let value := halves (a%65536) (b%65536) false
  guard (value ≥ ↑bias)
  return ⟨hi,lo,value.toNat⟩

/-- Setting the base field of ADDIS to zero selects the constant zero.
Only the validated r12 byte changes. Both immediates come from the
resolver's .TOC. value, checked again after placement. -/
def absolute (pairs : List Pair) (p : InputPlan) : InputPlan :=
  let changed := pairs.flatMap fun q => [{q.hi with code := 6},{q.lo with code := 4,addend := 0}]
  let rows := p.rows.map fun r =>
    (changed.find? fun s => s.offset == r.offset && s.owner == r.owner).getD r
  let parts := p.job.parts.map fun part =>
    let sites := part.block.sites.map fun s =>
      if pairs.any (fun q => q.hi.owner == s.owner && q.hi.offset+2 == s.offset)
      then {s with addend := 0x40} else s
    {part with block.sites := sites}
  {p with rows, job := {p.job with parts,source.blocks := parts.map Part.block}}

private def anchor (v : View) (j : Job) (value : Nat) : Option Nat := do
  let base := value - bias
  guard (v.read base 8 != some value)
  let tables := j.parts.filter (·.name == LinkReserved.ascii ".toc")
  if let [table] := tables then
    guard ((v.read base 8).isSome)
    return table.block.id
  guard (tables.isEmpty && v.known.lookup j.start.sectionId == some base)
  return j.start.sectionId

/-- Rebind the synthetic definition to the observed contributing
section. It still has exactly the same ABI bias. No new input symbol
or absolute target comes from the candidate executable. -/
def rebind (j : Job) (id : Nat) : Job := Id.run do
  let owner := Got.owner j
  let some got := j.parts.find? (·.block.id == owner) | return j
  let update := fun (o : Object) =>
    {o with defs := o.defs.map fun d =>
      if d.sectionId == owner && d.key == tocKey then {d with sectionId := id} else d}
  let input := {j.source.input with regular := j.source.input.regular.map update}
  let parts := (j.parts.filter (·.block.id != owner)).map fun p =>
    if p.block.id == id then {p with labels := p.labels ++ got.labels} else p
  return {j with parts,source := {j.source with input,blocks := parts.map Part.block}}

def shape (v : View) (p : InputPlan) : InputPlan := Id.run do
  let pairs := p.rows.filterMap (observe v p)
  let first :: _ := pairs | return p
  let direct := absolute pairs p
  let some id := anchor v p.job first.value | return direct
  return {direct with job := rebind direct.job id}

end LinkReference.Arch.Infer.PowerSetup
