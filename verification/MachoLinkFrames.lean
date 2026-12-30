import MachoLinkReadAtoms
import MachoLinkReloc
import MachoLinkRuntimeFrames

/-! The unwind records in an object's `__eh_frame`. They name their CIE,
function and exception table by distances, some of which have no relocation, as
the assembler already knew them. `ObjectFile.explicit` gives each of these fields
a relocation between two symbols, so that the linker can move, drop and
check the records like any other data. -/
namespace MachoLink
open CoreLink Relr.Elf

namespace Frames

/-- A name for an address, which neither divides a section nor starts a function. -/
def mark (section_ address : Nat) : Symbol := ⟨"",.inside section_,address,false,false,0x200⟩

/-- A CIE, with its own symbol and that of its personality function. -/
structure Common where
  start : Nat
  personality : Option Nat
  contents : Runtime.Frames.Common

structure State where
  symbols : Array Symbol
  /-- The fixups that this module adds. -/
  added : Array Fixup := #[]
  commons : Std.HashMap Nat Common := {}
  records : Array FrameRecord := #[]

/-- Where an end of a distance is, not counting the addend. That of a
section is an address already. -/
def place (f : ObjectFile) : Target → Result Int
  | .section_ _ => .ok 0
  | .symbol i => match f.symbols[i]?.filter (·.location matches .inside _) with
    | some y => .ok y.value
    | none => .error "an unwind record is about a symbol of another file"

/-- The distance in a field, as the object states it. -/
def distance (f : ObjectFile) (s : Section) (fixups : Std.HashMap Nat Fixup) (p width : Nat) : Result Int := do
  let stored := Reloc.implicit f.arch 0 (.number width) (← field s.data p width)
  let some q := fixups[p]? | return stored
  let some minus := q.kind.minus | throw s!"the unwind record's field at {p} is not a distance"
  require (q.kind.code == 0 && q.kind.width == width) s!"the unwind record's field at {p} has another size"
  return stored+q.addend+(← place f q.target)-(← place f minus)

/-- Say with a relocation that a field holds the distance to `target` from `from_`. -/
def State.relate (x : State) (p width target from_ : Nat) : State :=
  { x with added := x.added.push ⟨p,⟨0,width,false,some (.symbol from_)⟩,.symbol target,0⟩ }

def State.name (x : State) (section_ address : Nat) : State × Nat :=
  ({ x with symbols := x.symbols.push (mark section_ address) },x.symbols.size)

/-- A symbol for whatever is at an address of the object. -/
def State.find (x : State) (f : ObjectFile) (address : Int) : Result (State × Nat) := do
  let some k := f.sections.findIdx? fun s => s.address ≤ address && address < s.address+s.size
    | throw s!"an unwind record is about {address}, which is outside every section"
  return x.name k address.toNat

/-- Make a pointer that counts from its own field explicit, and return its target. -/
def State.point (x : State) (f : ObjectFile) (k : Nat) (fixups : Std.HashMap Nat Fixup) (p encoding : Nat) :
    Result (State × Nat) := do
  let s := f.sections[k]!
  let width ← Runtime.Frames.width (encoding%16)
  require (encoding/16 == 1) s!"unsupported unwind pointer encoding {encoding}"
  let (x,target) ← x.find f (s.address+p+(← distance f s fixups p width))
  let (x,here) := x.name k (s.address+p)
  return (x.relate p width target here,target)

/-- The CIE from `p` to `next`. -/
def State.common (x : State) (f : ObjectFile) (k : Nat) (p next : Nat) : Result State := do
  let s := f.sections[k]!
  let contents ← Runtime.Frames.common s.data ⟨0,0,s.data.size⟩ (p+8) next
  -- Its only fixup is for the cell of the personality function.
  let personality ← match (s.fixups.filter fun q => p ≤ q.offset && q.offset < next).toList, contents.personality with
    | [], none => pure none
    | [q], some _ =>
      require (q.kind.code == if f.arch == .x64 then 4 else 7) "a personality function is not named by its cell"
      let .symbol i := q.target | throw "a personality function has no symbol"
      pure (some i)
    | _, _ => throw s!"the CIE at {p} has unexpected relocations"
  let (x,start) := x.name k (s.address+p)
  return { x with commons := x.commons.insert p ⟨start,personality,contents⟩ }

/-- The record of a function from `p` to `next`. -/
def State.frame (x : State) (f : ObjectFile) (k : Nat) (fixups : Std.HashMap Nat Fixup) (p next : Nat) :
    Result State := do
  let s := f.sections[k]!
  let b := s.data
  let back := (p+4 : Int)-(← distance f s fixups (p+4) 4)
  let some c := if back < 0 then none else x.commons[back.toNat]? | throw s!"the unwind record at {p} has no CIE"
  let (x,here) := x.name k (s.address+p+4)
  let x := x.relate (p+4) 4 here c.start
  let width ← Runtime.Frames.width (c.contents.pointer%16)
  let (x,function) ← x.point f k fixups (p+8) c.contents.pointer
  let size := p+8+width
  require (!fixups.contains size) "the size of a function has a relocation"
  let length ← field b size width
  let after := size+width
  let mut x := x
  let mut lsda := none
  let mut rest := after
  if c.contents.augmented then
    let (n,q) ← Runtime.Frames.leb b next after
    rest := q+n
    if c.contents.lsda != 255 then
      let width ← Runtime.Frames.width (c.contents.lsda%16)
      -- A function without an exception table has zero here.
      if fixups.contains q || (← field b q width) != 0 then
        let (y,target) ← x.point f k fixups q c.contents.lsda
        x := y
        lsda := some target
  require (after ≤ next && rest ≤ next) s!"truncated unwind record at {p}"
  let program := c.contents.program ++ b.extract rest next
  return { x with records := x.records.push ⟨k,p,function,c.personality,lsda,length,program⟩ }

/-- All records of section `k`. A length of zero is none. -/
def section_ (f : ObjectFile) (k : Nat) (x : State) : Result (State × Section) := do
  let s := f.sections[k]!
  let fixups := s.fixups.foldl (fun (m : Std.HashMap Nat Fixup) q => m.insert q.offset q) {}
  let mut x := { x with commons := {}, added := #[] }
  for p in ← Read.frameCuts s.data do
    let size ← field s.data p 4
    if size == 0 then continue
    require (4 < size && size < 0xfffffff0) s!"unsupported size of the unwind record at {p}"
    let next := p+4+size
    if !fixups.contains (p+4) && (← field s.data (p+4) 4) == 0 then x ← x.common f k p next
    else x ← x.frame f k fixups p next
  -- The new relocations say everything that the fields did.
  let replaced := x.added.foldl (fun (m : Std.HashSet Nat) q => m.insert q.offset) {}
  let data := x.added.foldl (fun b q => (List.range q.kind.width).foldl (fun b i => b.set! (q.offset+i) 0) b) s.data
  return (x,{ s with data, fixups := s.fixups.filter (!replaced.contains ·.offset) ++ x.added })

end Frames

/-- Give every reference of an unwind record a relocation, and list the records. -/
def ObjectFile.explicit (f : ObjectFile) : Result ObjectFile := label f.path do
  let mut x : Frames.State := { symbols := f.symbols }
  let mut sections := f.sections
  for k in [0:f.sections.size] do
    if Read.isFrames f.sections[k]! then
      let (y,s) ← label "__eh_frame" (Frames.section_ f k x)
      x := y
      sections := sections.set! k s
  return { f with symbols := x.symbols, sections, frames := x.records }

end MachoLink
