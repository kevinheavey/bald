import LinkReferenceArchDecode
import LinkReferenceAArch64Relax
import LinkReferenceRiscV
import LinkReferenceStripped

/-! Recover candidate addresses and instruction sizes from an external
static ELF. None of these hints substitutes for re-encoding and validating
the complete live image at the resulting placement. -/
namespace LinkReference.Arch.Infer
open LinkObjects LinkPlan LinkObjects.Hints Relr.Elf Relr.Elf.Objects Relr.Mapping

structure View where
  file : ByteArray
  loads : List Segment
  known : Addresses

def View.read (v : View) (pc width : Nat) : Option Nat := do
  let off ← mapRange v.loads v.file.size pc width
  return number v.file off width

def View.pc (v : View) (r : Fixup) : Option Nat := do
  return (← v.known.lookup r.owner) + r.offset

/-- Recognize an IP0 absolute or PC-relative branch island. Permission
and target checks are separate from this address hint. -/
def View.veneer (v : View) (pc : Nat) (short : Bool := false) : Option (Nat × Nat) := do
  let a ← v.read pc 4
  -- A one-instruction B island is indistinguishable from a function
  -- that tail-calls another. Only try it during final validation.
  if short && a / 2^26 == 5 then
    let addr := ↑pc + AArch64.branchDelta a
    guard (decide (0 ≤ addr ∧ addr < 2^64))
    return (addr.toNat,4)
  let b ← v.read (pc+4) 4
  if a == 0x58000050 && b == 0xd61f0200 then return (← v.read (pc+8) 8,16)
  guard (a &&& 0x9f00001f == 0x90000010 && b &&& 0xffc003ff == 0x91000210)
  guard ((← v.read (pc+8) 4) == 0xd61f0200)
  let addr := (↑(pc/4096) + AArch64.pageDelta a)*4096 + ↑(b/1024%4096)
  guard (addr ≥ 0)
  return (addr.toNat,12)

private def armLow (r low : Fixup) : Bool :=
  low.owner == r.owner && low.key == r.key && low.addend == r.addend &&
    (if r.code == 311 then low.code == 312 else [277,278,284,285,286,299].contains low.code)

def arm (v : View) (rs : List Fixup) (r : Fixup) (pc : Nat) : Option Int := do
  let w ← v.read pc r.width
  match r.code with
  | 257 | 258 | 259 => return w
  | 260 | 261 | 262 =>
    let size : Int := 256^r.width
    return ↑pc + (if ↑w < size/2 then ↑w else ↑w-size)
  | 282 | 283 =>
    let addr := ↑pc + AArch64.branchDelta w
    if let some (dest,_) := v.veneer addr.toNat then return dest
    return addr
  | 279 => return ↑pc + AArch64.scaledDelta w 14
  | 273 | 280 | 309 => return ↑pc + AArch64.scaledDelta w 19
  | 274 => return ↑pc + AArch64.pageDelta w
  | 275 | 276 | 311 =>
    if r.code == 275 && w == 0xd503201f then
      return ↑(pc+4) + AArch64.pageDelta (← v.read (pc+4) 4)
    let lo ← rs.find? (armLow r)
    let next ← v.pc lo
    let inst ← v.read next 4
    let scale := match lo.code with
      | 284 => 2 | 285 => 4 | 286 | 312 => 8 | 299 => 16 | _ => 1
    return (↑(pc/4096) + AArch64.pageDelta w)*4096 + ↑(inst/1024%4096*scale)
  | _ => none

private def rvLow (j : Job) (r low : Fixup) : Bool :=
  if r.code == 26 then
    (low.code == 27 || low.code == 28) && low.key == r.key && low.addend == r.addend
  else (low.code == 24 || low.code == 25) && (low.winner j).any fun d =>
    d.sectionId == r.owner && d.value == r.offset

def rv (v : View) (j : Job) (rs : List Fixup) (r : Fixup) (pc : Nat) : Option Int := do
  guard ([1,2,16,17,18,19,20,23,26,44,45,57].contains r.code)
  if r.width == 0 then
    let low ← v.read pc 4
    let source := low/32768%32
    let base ← if source == 0 then pure 0 else do
      guard (source == 3)
      RiscV.gpAddress j (v.known.map fun (id,a) => ⟨id,a,0⟩)
    let i := if low%128 == 0x23 then (low/2^25*32+low/128%32)*2^20 else low
    return ↑base + RiscV.pairDelta 0 i
  let w ← v.read pc r.width
  match r.code with
  | 1 | 2 => return w
  | 57 => return ↑pc + (if w < 2^31 then (↑w : Int) else ↑w-2^32)
  | 16 => return ↑pc + RiscV.branchDelta w
  | 44 => return ↑pc + RiscV.cbDelta w
  | 17 | 18 | 19 | 45 =>
    if r.width == 2 then return ↑pc + RiscV.cjDelta w
    if r.width == 4 then return ↑pc + RiscV.jalDelta w
    return ↑pc + RiscV.pairDelta (w%2^32) (w/2^32)
  | 20 | 23 | 26 =>
    let lo ← rs.find? (rvLow j r)
    let inst ← v.read (← v.pc lo) 4
    let lower := if lo.code == 25 || lo.code == 28 then
        (inst/2^25*32 + inst/128%32)*2^20 else inst
    if r.code != 26 then return ↑pc + RiscV.pairDelta w lower
    if r.width == 4 then return RiscV.pairDelta w lower
    let hi : Int := ↑(w/4096%2*32+w/4%32)
    return (if hi < 32 then hi else hi-64)*4096 + RiscV.pairDelta 0 lower
  | _ => none

def address (v : View) (p : InputPlan) (r : Fixup) : Option Int := do
  let pc ← v.pc r
  if p.arch.machine == 183 then arm v p.rows r pc else rv v p.job p.rows r pc

/-- Production linkers can order the GOT by symbol index instead of
first use. Reorder the same distinct keys using their observed slots.
Every use and every pointer is rechecked with the chosen permutation. -/
def order (v : View) (p : InputPlan) : InputPlan := Id.run do
  if !p.rows.any (fun r => p.arch.got r.code) then return p
  let j := p.job
  let id := Got.owner j
  let some got := j.parts.find? (·.block.id == id) | return p
  let observed := p.rows.filterMap fun r => do
    guard (p.arch.got r.code)
    return (← r.key,← address v p r)
  let keys := got.block.sites.filterMap Site.key
  let ordered := keys.mergeSort fun a b =>
    (observed.lookup a).getD 0 ≤ (observed.lookup b).getD 0
  let parts := j.parts.map fun part => if part.block.id == id then Got.part j ordered else part
  return {p with job := {j with parts, source.blocks := parts.map Part.block}}

def follow (v : View) (p : InputPlan) (r : Fixup) : Option (Nat × Nat) := do
  let (id,off) ← if p.arch.got r.code then do
      let offset ← (r.slot p.job []).toOption
      pure (Got.owner p.job, (offset : Int))
    else do
      let d ← r.winner p.job
      pure (d.sectionId, (d.value : Int) + r.addend)
  guard ((v.known.lookup id).isNone && p.job.parts.any (·.block.id == id))
  let address ← address v p r
  return (id,((address - off) % 2^64).toNat)

/-- Read potential shortened forms only at sites eligible under the
original RELAX, register, RVC and label rules. A wrong guess will fail
the final address, symbol, opcode or data checks. -/
def observedEdits (v : View) (p : InputPlan) : List RiscV.Edit := Id.run do
  if !p.arch.mayRelax then return []
  let mut seen : List RiscV.Edit := []
  let mut choices := []
  for r in p.rows.mergeSort (fun a b => a.offset ≤ b.offset) do
    let some base := v.known.lookup r.owner | continue
    let offset := RiscV.shift seen r.owner r.offset
    if r.code == 43 then
      seen := {site := r, kept := RiscV.needed offset (RiscV.boundary r.width)} :: seen
      continue
    let some e := RiscV.candidate p.job p.rows p.arch.mayUseGP r | continue
    let some w := v.read (base+offset) 2 | continue
    let op := if r.code == 26 then 0x6001 else 0xa001
    let narrow := e.kept == 2 || RiscV.compressible r
    let size := if narrow && w &&& 0xe003 == op then 2
      else if e.kept == 0 && [3,0x13,0x1b,0x23].contains (w%128) then 0
      else if r.width == 8 && w%128 == 0x6f then 4 else r.width
    if size < r.width then
      seen := {e with kept := size} :: seen
      choices := {e with kept := size} :: choices
  return choices

/-- Use the form of the second instruction to propose switching away
from the GOT. The decoder of the first instruction distinguishes ADRP
from NOP. Both instructions and the target are checked at final placement. -/
def directPair (v : View) (hi : Fixup) : Bool := Id.run do
  let some pc := v.pc hi | return false
  let some lo := v.read (pc+4) 4 | return false
  return lo &&& 0xffc00000 == 0x91000000 || lo &&& 0x9f000000 == 0x10000000

def shape (v : View) (p : InputPlan) : ResultOf InputPlan := do
  if p.arch.machine == 183 then
    AArch64.checkBranches p.job p.rows
    if !p.arch.mayRelax then return order v p
    let (j,rows) ← AArch64.Relax.direct p.job p.rows (directPair v)
    return order v {p with job := j, rows}
  need (p.arch.machine == 243) "unsupported audit machine"
  let edits ← RiscV.padding p.job p.rows (observedEdits v p)
  let placed ← RiscV.resize edits p.job
  return order v {p with job := placed, rows := p.rows.map (RiscV.moveFixup p.job edits)}

/-- Revisit widths when a newly discovered address exposes more code.
Each nonterminal pass discovers a contribution. Always start edits in
input coordinates, including on the last pass. -/
def recover (p : InputPlan) (v : View) : Nat → ResultOf (InputPlan × Addresses)
  | 0 => return (← shape v p,v.known)
  | fuel+1 => do
    let q ← shape v p
    let extra := (q.rows.filterMap (follow v q) ++
      Hints.inferred q.job v.file v.loads v.known).eraseDups
    if extra.isEmpty then return (q,v.known)
    recover p {v with known := extra ++ v.known} fuel

end LinkReference.Arch.Infer
