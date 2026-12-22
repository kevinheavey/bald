import LinkPicFixed

/-! GNU ld can replace a GOT load with a direct address in a fixed
executable. With --no-relax it can still replace unresolved weak
references. Both forms use seven bytes, preserve the destination
register and leave flags unchanged. -/
namespace LinkReference.Pic.DirectLoad
open LinkObjects LinkPlan LinkResolve Relr.Elf

structure Change where
  site : Site
  immediate : Bool
  edits : List Edit

def immediateEdits (n rex modrm : Nat) : List Edit :=
  let dst := (modrm / 8) % 8
  [⟨n-3,if rex == 0x4c then 0x49 else 0x48⟩,⟨n-2,0xc7⟩,⟨n-1,0xc0+dst⟩]

/-- A definition whose value happens to be zero is still a provider.
Only the reserved table symbol can have a synthetic zero winner. -/
def absentKey (src : Fixed.Resolution) (a : Site) :=
  (src.weakDynamic && a.key == some (key WeakDynamic.name.bytes)) ||
    (a.weakUndef && a.key.any fun k =>
      (lookup src.job.source.input k).isNone && weakOnly src.job.source.input k)

/-- A range endpoint is represented by an absolute assignment, but
its address has been checked independently against the selected bytes. -/
def boundary (src : Fixed.Resolution) (k : Nat) :=
  src.groups.any (fun x => key x.edge.name.bytes == k) ||
    src.supplied.any (fun x => key x.name.bytes == k)

def permitted (src : Fixed.Resolution) (relax : Bool) (a : Site) :=
  absentKey src a || (relax && (a.key.any (boundary src) || relaxable src.job a.key))

/-- A byte before REX.W can be part of the previous instruction,
for example the 0x36 displacement of a short conditional jump. CS,
DS, ES and SS overrides have no effect on this load in long mode.
Keep rejecting FS, GS, an address-size override or a prefix chain. -/
def flat (p : Part) (n : Nat) :=
  !extraPrefix p n || (n > 0 && !extraPrefix p (n-1) &&
    (literalAt p (n-1)).any fun b => [0x26,0x2e,0x36,0x3e].contains b)

/-- The candidate opcode suggests a direct encoding. Validate all
source bytes and the destination register independently of that hint. -/
def decode (src : Fixed.Resolution) (relax : Bool) (opcode : Site → Option Nat) (p : Part) (a : Site) :
    Option Change := do
  let n := a.offset
  let code := p.got.lookup n
  guard (a.kind == .pc32 && (code == some 9 || code == some 42) &&
    partPermissions p == 5 && a.addend == -4 && n ≥ 3 && flat p (n-3) &&
    permitted src relax a && opcode a != some 0x8b)
  let rex ← literalAt p (n-3)
  let rm ← literalAt p (n-1)
  guard ((rex == 0x48 || rex == 0x4c) && literalAt p (n-2) == some 0x8b && rm &&& 0xc7 == 5)
  if code == some 9 || (relax && opcode a == some 0x8d) then return ⟨a,false,[⟨n-2,0x8d⟩]⟩
  return ⟨a,true,immediateEdits n rex rm⟩

def replace (cs : List Change) (a : Site) : Site :=
  if a.kind == .literal then
    match (cs.flatMap Change.edits).find? (·.offset == a.offset) with
    | none => a
    | some e => {a with addend := e.value}
  else if cs.any (fun c => c.immediate && decide (c.site = a)) then
    {a with kind := .signed32, addend := 0}
  else a

def changes (src : Fixed.Resolution) (relax : Bool) (opcode : Site → Option Nat) (p : Part) :=
  if p.got.isEmpty then [] else p.block.sites.filterMap (decode src relax opcode p)

def adjust (p : Part) (cs : List Change) : Part :=
  if cs.isEmpty then p else
    {p with block.sites := p.block.sites.map (replace cs)
            got := p.got.filter fun row => !cs.any (·.site.offset == row.1)}

def alternate (src : Fixed.Resolution) (relax : Bool) (opcode : Site → Option Nat) : Option Job := do
  let j := src.job
  let ps := j.parts.map fun p => (p,changes src relax opcode p)
  guard (ps.any fun t => !t.2.isEmpty)
  let parts := ps.map fun t => adjust t.1 t.2
  return {j with parts, source := {j.source with blocks := parts.map Part.block, gc := false}}

end LinkReference.Pic.DirectLoad
