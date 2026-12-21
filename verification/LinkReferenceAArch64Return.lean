import LinkReferenceArch

/-! Protect sequential execution when an ordinary B or BL veneer
separates executable contributions. A call can return to the first
byte after its input. That byte must skip every appended transfer. -/
namespace LinkReference.AArch64.Returns
open Arch LinkObjects LinkPlan

def ordinary (r : Fixup) := r.code == 282 || r.code == 283

/-- Use the packed order, including script reordering. No sequential
edge crosses the last instruction if that instruction is a B. -/
def neighbours (j : Job) :=
  let xs := (slots j).filter fun s => s.part.size > 0
  xs.zip xs.tail

def terminal (rs : List Fixup) (p : Part) :=
  rs.any fun r => r.owner == p.block.id && r.offset+4 == p.size && r.code == 282

def adjacent (rs : List Fixup) (pair : Slot × Slot) :=
  let (a,b) := pair
  partPermissions a.part == 5 && partPermissions b.part == 5 &&
    a.piece.addr + a.part.size == b.piece.addr && !terminal rs a.part

def owners (j : Job) (rs : List Fixup) :=
  ((neighbours j).filter (adjacent rs)).flatMap fun (a,b) => [a.part.block.id,b.part.block.id]

/-- The first contribution needs a guard at its end. Raising the
alignment of the second one can also introduce a four-byte gap. -/
def protect (j : Job) (rs : List Fixup) : List Fixup :=
  if rs.any (fun r => ordinary r && !r.relax) then
    let ids := owners j rs
    rs.map fun r => if ordinary r && ids.contains r.owner then {r with relax := true} else r
  else rs

/-- A guard can end in alignment padding before the following code.
Only bridge the space due to that alignment, within one executable load. -/
def gaps (j : Job) (ids : List Nat) : List (Nat × Nat) :=
  (neighbours j).filterMap fun (a,b) =>
    let pos := a.piece.addr + a.part.size
    let gap := b.piece.addr - pos
    if ids.contains a.part.block.id && a.output.region.addr == b.output.region.addr &&
        partPermissions a.part == 5 && Packing.roundTo (max 1 b.part.alignment) pos == b.piece.addr &&
        pos % 4 == 0 && gap % 4 == 0 && gap > 0 && gap < 134217728 then
      some (a.part.block.id,gap)
    else none

def bridge (padding : List (Nat × Nat)) (p : Part) : Part := Id.run do
  let some gap := padding.lookup p.block.id | return p
  let inst := if gap == 4 then 0xd503201f else 0x14000000 + gap/4
  return {p with size := p.size+4,block.sites := word p.block.id p.size inst :: p.block.sites}

/-- An independent linker can place the continuation immediately
after the caller and put its thunk elsewhere. -/
def continues (j : Job) (l : Layout) (p : Part) :=
  (neighbours j).any fun (a,b) =>
    a.part.block.id == p.block.id && partPermissions b.part == 5 &&
      (atId l b.part.block.id).address == (atId l p.block.id).address + p.size

end LinkReference.AArch64.Returns
