import MachoLinkOutput

/-! Thunks for arm64 calls. A `bl` reaches 128 MB. A program with more code has
islands of thunks in it, each a jump to a symbol that some nearby call cannot reach.

Where they go is only a matter of size: a call goes through a thunk if it has
to and one is near, and otherwise the link fails, since its field cannot hold the distance. -/
namespace MachoLink
open CoreLink
open Std

/-- All thunks, with their symbols. -/
def Output.thunks (x : Output) : List (Referent × Nat) := x.layout.thunks.toList.flatMap fun (r,all) => all.map (r,·)

namespace Thunks
open Reloc (Form)

/-! ### Machine code -/

/-- `adrp x16, page; add x16, x16, #low; br x16`. Calls may change x16. -/
def write (address target : Nat) : Result ByteArray := do
  let page ← Form.page.write 0x90000010 address target
  let low ← Form.low.write 0x91000210 (address+4 : Nat) target
  return le 4 page ++ le 4 low ++ le 4 0xd61f0200

/-- Where the thunk at an address jumps, from its machine code at a file position. -/
def target (b : ByteArray) (address p : Nat) : Option Nat := do
  let word := fun i => Relr.Elf.number b (p+4*i) 4
  guard (p+12 ≤ b.size ∧ word 0 &&& 0x9f00001f = 0x90000010 ∧ word 1 &&& 0xffc003ff = 0x91000210 ∧ word 2 = 0xd61f0200)
  return ((← Form.page.read (word 0) address)+(← Form.low.read (word 1) (address+4 : Nat))).toNat

/-! ### Placement -/

/-- An island serves this much code before it. The rest of the 128 MB is for the islands themselves. -/
def group : Nat := 96*2^20

def reach : Nat := 2^27

/-- The thunks to put after each piece, from a layout without any. -/
def wanted (x : Output) : HashMap Nat (Array Referent) := Id.run do
  let code := x.layout.sections.toList.filter fun s => s.segment == "__TEXT" && s.flags &&& 0x80000400 != 0
  let some first := code.head? | return {}
  let some last := code.getLast? | return {}
  if x.job.arch == .x64 || last.address+last.size < first.address+reach then return {}
  -- The last piece of each group, and the group of each piece.
  let mut ends : Array Nat := #[]
  let mut groups : HashMap Nat Nat := {}
  let mut start := 0
  for p in x.layout.parts do
    if !p.code then continue
    for (i,_) in p.pieces do
      let some a := (x.layout.places[i]?).join | continue
      if ends.isEmpty || start+group < a+x.plan.pieces.all[i]!.size then
        start := a
        ends := ends.push i
      else ends := ends.set! (ends.size-1) i
      groups := groups.insert i (ends.size-1)
  -- The longest call from each group to each symbol. Short ones cannot become too long.
  let mut calls : Numbered (Nat × Referent) := {}
  let mut lengths : Array Nat := #[]
  for f in x.fields do
    if f.fixup.kind.code != 2 || f.fixup.addend != 0 then continue
    let .symbol i := f.fixup.target | continue
    let r := x.job.resolved.referent f.file i
    let some a := x.landing r | continue
    let some g := groups[f.piece]? | continue
    let length := max (a-f.address) (f.address-a)
    if length < reach/2 then continue
    calls := calls.add (g,r)
    let n := calls.index[(g,r)]!
    lengths := if n < lengths.size then lengths.set! n (max lengths[n]! length) else lengths.push length
  -- Thunks move code and make other calls longer, by no more than this. Each island can also change the
  -- padding before one piece.
  let align := x.layout.parts.foldl (fun n p => if p.code then max n p.align else n) 4
  let growth := Layout.thunkSize*calls.all.size+ends.size*(align+4)
  let mut out : HashMap Nat (Array Referent) := {}
  for (g,r) in calls.all, length in lengths do
    if reach ≤ length+growth+4 then out := out.insert ends[g]! ((out.getD ends[g]! #[]).push r)
  return out

/-- The parts of a layout, with the thunks that it needs. -/
def add (x : Output) : Result (Array Part) := do
  let wanted := wanted x
  if wanted.isEmpty then return x.layout.parts
  x.layout.parts.mapM fun p => do
    if !p.code || p.pieces.isEmpty then return p
    let mut q := { p with size := 0, pieces := #[] }
    for (i,_) in p.pieces do
      q ← Layout.Part.push q i x.plan.pieces.all[i]!
      let some targets := wanted[i]? | continue
      let start := Layout.alignUp q.size 4
      q := { q with align := max q.align 4, size := start+Layout.thunkSize*targets.size, islands := q.islands.push (start,targets) }
    return q

end Thunks
end MachoLink
