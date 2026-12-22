import LinkReferenceLoongArchInfer
import LinkReferencePPC64Infer
import LinkReferenceArchDecode
import LinkReferenceAArch64Relax
import LinkReferenceArchOffsets

/-! Recover candidate addresses and instruction sizes from an external
static ELF. None of these hints substitutes for re-encoding and validating
the complete live image at the resulting placement. -/
namespace LinkReference.Arch.Infer
open LinkObjects LinkPlan LinkObjects.Hints Relr.Elf Relr.Elf.Objects Relr.Mapping

/-- Recognize an IP0 absolute or PC-relative branch island. Permission
and target checks are separate from this address hint. -/
def View.veneer (v : View) (pc : Nat) (short : Bool := false) : Option (Nat × Nat) := do
  let a ← v.read pc 4
  -- A one-instruction B island is indistinguishable from a function
  -- that tail-calls another. Discovery requires an adjacent guard.
  if short && a / 2^26 == 5 then
    let addr := ↑pc + AArch64.branchDelta a
    guard (decide (0 ≤ addr ∧ addr < 2^64))
    return (addr.toNat,4)
  let b ← v.read (pc+4) 4
  if a == 0x58000050 && b == 0xd61f0200 then return (← v.read (pc+8) 8,16)
  guard (a &&& 0x9f00001f == 0x90000010 && b &&& 0xffc003ff == 0x91000210)
  guard ((← v.read (pc+8) 4) == 0xd61f0200)
  let addr := AArch64.pageAddress pc a b 277
  guard (addr ≥ 0)
  return (addr.toNat,12)

def armTarget (r : Fixup) (pc w : Nat) : Int :=
  ↑pc + if AArch64.conditional r.code then AArch64.scaledDelta w (AArch64.bits r.code)
    else AArch64.branchDelta w

private def armLow (r low : Fixup) : Bool :=
  low.owner == r.owner && low.key == r.key && low.addend == r.addend &&
    (if r.code == 311 then low.code == 312 else [277,278,284,285,286,299].contains low.code)

def arm (v : View) (j : Job) (rs : List Fixup) (r : Fixup) (pc : Nat) : Option Int := do
  let w ← v.read pc r.width
  match r.code with
  | 257 | 258 | 259 => return w
  | 307 | 308 =>
    let base ← v.known.lookup (Got.owner j)
    let size : Int := 256^r.width
    return ↑base + (if ↑w < size/2 then ↑w else ↑w-size)
  | 300 | 301 | 310 | 313 =>
    let base ← v.known.lookup (Got.owner j)
    if r.code == 313 then return ↑(base/4096*4096 + w/1024%4096*8)
    if r.code == 310 then return ↑(base + w/1024%4096*8)
    return ↑(base+w/32%65536)
  | 315 =>
    let delta : Int := if w < 2^31 then ↑w else ↑w-2^32
    return ↑pc + delta - r.addend
  | 260 | 261 | 262 | 314 =>
    let size : Int := 256^r.width
    return ↑pc + (if ↑w < size/2 then ↑w else ↑w-size)
  | 282 | 283 =>
    let addr := ↑pc + AArch64.branchDelta w
    if let some (dest,_) := v.veneer addr.toNat then return dest
    return addr
  | 279 | 280 =>
    let a := armTarget r pc w
    if r.relax then
      let some part := j.parts.find? (·.block.id == r.owner) | return a
      if r.leadingEnd.isSome || a ≥ ↑(pc-r.offset+part.size+4) then
        let single := v.read (a.toNat-4) 4 == some 0x14000002
        if let some (dest,_) := v.veneer a.toNat single then return dest
    return a
  | 273 | 309 => return ↑pc + AArch64.scaledDelta w 19
  | 274 => return ↑pc + AArch64.pageDelta w
  | 275 | 276 | 311 =>
    if r.code == 275 && w == 0xd503201f then
      return ↑(pc+4) + AArch64.pageDelta (← v.read (pc+4) 4)
    let lo ← rs.find? (armLow r)
    let next ← v.pc lo
    let inst ← v.read next 4
    return AArch64.pageAddress pc w inst lo.code
  | _ => none

private def rvLow (j : Job) (r low : Fixup) : Bool :=
  if r.code == 26 then
    (low.code == 27 || low.code == 28) && low.key == r.key && low.addend == r.addend
  else (low.code == 24 || low.code == 25) && (low.winner j).any fun d =>
    d.sectionId == r.owner && d.value == r.offset

def rv (v : View) (j : Job) (rs : List Fixup) (r : Fixup) (pc : Nat) : Option Int := do
  if r.code == RiscV.Far.code then return ↑(← v.read (pc + RiscV.Far.slot pc) 8)
  guard ([1,2,16,17,18,19,20,23,26,41,44,45,57,59].contains r.code)
  if r.width == 0 then
    -- Skip the stack saves that can now occupy the old upper's PC.
    -- The rebased lows are marked in the edited coordinates.
    let first ← ((rs.filter fun lo => lo.owner == r.owner && lo.offset ≥ r.offset &&
      lo.relativeTo.isSome).map Fixup.offset).min?
    let site := pc + (first - r.offset)
    let head ← v.read site 2
    if head &&& 0xe003 == 0x4001 then return RiscV.liValue head
    let low ← v.read site 4
    let source := low/32768%32
    let base ← if source == 0 then pure 0 else do
      guard (source == 3)
      RiscV.gpAddress j (v.known.map fun (id,a) => ⟨id,a,0⟩)
    return ↑base + RiscV.addressDelta 0 low (low%128 == 0x23)
  let w ← v.read pc r.width
  match r.code with
  | 1 | 2 => return w
  | 41 | 57 | 59 =>
    let addr := ↑pc + (if w < 2^31 then (↑w : Int) else ↑w-2^32)
    -- Infer the slot itself, even if the table word points inside it.
    return if r.code == 41 then addr - r.addend else addr
  | 16 => return ↑pc + RiscV.branchDelta w
  | 44 => return ↑pc + RiscV.cbDelta w
  | 17 | 18 | 19 | 45 =>
    if r.width == 2 then return ↑pc + RiscV.cjDelta w
    if r.width == 4 then return ↑pc + RiscV.jalDelta w
    return ↑pc + RiscV.pairDelta (w%2^32) (w/2^32)
  | 20 | 23 | 26 =>
    let lo ← rs.find? (rvLow j r)
    let inst ← v.read (← v.pc lo) 4
    let offset := fun hi => RiscV.addressDelta hi inst (RiscV.isStore lo.code)
    if r.code != 26 then return ↑pc + offset w
    if r.width == 4 then return offset w
    let hi : Int := ↑(w/4096%2*32+w/4%32)
    return (if hi < 32 then hi else hi-64)*4096 + offset 0
  | _ => none

def address (v : View) (p : InputPlan) (r : Fixup) : Option Int := do
  let pc ← v.pc r
  match p.arch.machine with
  | 21 => power v p.job p.rows r pc
  | 183 => arm v p.job p.rows r pc
  | 243 => rv v p.job p.rows r pc
  | 258 => loong v p.rows r pc
  | _ => none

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

/-- Decode the final site, then undo the target's displacement in the
original input. A section-symbol addend names an input byte. An ordinary
addend is an offset to subtract from the observed address. -/
def follow (v : View) (p q : InputPlan) (src r : Fixup) : Option (Nat × Nat) := do
  -- A branch to a relay has no symbol. Its decoded destination and
  -- the original offset of the guarded body identify the host input.
  if let some host := src.islandOwner then
    guard (p.arch.machine == 243 && src.code == RiscV.localBase + 17 &&
      (v.known.lookup host).isNone)
    let pc ← v.pc r
    let delta := RiscV.jalDelta (← v.read pc 4)
    return (host,← v.baseFor p host src.addend.toNat (↑pc + delta).toNat)
  -- A known symbol and a GOTREL word can locate a table whose
  -- address is never constructed by an instruction.
  if q.arch.gotBase r.code && (v.known.lookup (Got.owner q.job)).isNone then
    let bases := (v.known.map fun (id,a) => Base.mk id a 0) ++ q.job.absoluteBases
    if let some d := r.winner q.job then
      guard (bases.any (·.id == d.sectionId))
    let w ← v.read (← v.pc r) r.width
    let size : Int := 256^r.width
    let delta := if ↑w < size/2 then ↑w else ↑w-size
    return (Got.owner q.job, ((r.destination q.job bases - delta) % 2^64).toNat)
  let addr ← address v q r
  if q.arch.got r.code then
    let id := Got.owner q.job
    guard ((v.known.lookup id).isNone)
    let offset ← (r.slot q.job []).toOption
    return (id,((addr - offset) % 2^64).toNat)
  let (src,job) := if p.arch.machine == 21 then (r,q.job) else (src,p.job)
  let d ← src.winner job
  let id := d.sectionId
  guard ((v.known.lookup id).isNone && q.job.parts.any (·.block.id == id))
  let x : Int := ↑d.value + src.addend
  if !v.candidates.isEmpty && d.kind == 3 && 0 ≤ x then
    return (id,← v.baseFor p id x.toNat (addr % 2^64).toNat)
  return (id,← v.baseFor p id d.value ((addr-src.addend) % 2^64).toNat)

/-- Static GOT entries can expose an otherwise unnamed function after
a shortened prefix in its contribution. -/
def pointer (v : View) (p q : InputPlan) (s : Site) : Option (Nat × Nat) := do
  let (id,base) ← Hints.follow q.job v.file v.loads v.known s
  if v.candidates.isEmpty then return (id,base)
  let k ← s.key
  let before ← LinkResolve.lookup p.job.source.input k
  let after ← LinkResolve.lookup q.job.source.input k
  let addr := (base + after.value) % 2^64
  return (id,← v.baseFor p id before.value addr)

/-- Use the form of the second instruction to propose switching away
from the GOT. The decoder of the first instruction distinguishes ADRP
from NOP. Both instructions and the target are checked at final placement. -/
def directPair (v : View) (hi : Fixup) : Bool := Id.run do
  let some pc := v.pc hi | return false
  let some lo := v.read (pc+4) 4 | return false
  return lo &&& 0xffc00000 == 0x91000000 || lo &&& 0x9f000000 == 0x10000000

/-- Determine whether the candidate still loads a pointer. A full
direct pair has an ADDI at the second word. When the upper is gone,
look at the ADDI or C.LI at the original pair's remapped offset. -/
private def rvDirect (v : View) (edits : List RiscV.Edit) (hi : Fixup) : Bool := Id.run do
  let some base := v.known.lookup hi.owner | return false
  let pc := base + RiscV.shift edits hi.owner hi.offset
  let some w := v.read pc 2 | return false
  if w &&& 0xe003 == 0x4001 || w%128 == 0x13 then return true
  return w%128 == 0x17 && (v.read (pc+4) 4).any (· % 128 == 0x13)

def shape (v : View) (p : InputPlan) : ResultOf InputPlan := do
  if p.arch.machine == 21 then return powerShape v p
  if p.arch.machine == 183 then
    AArch64.checkBranches p.job p.rows
    if !p.arch.mayRelax then return order v p
    let (j,rows) ← AArch64.Relax.direct p.job p.rows (directPair v)
    return order v {p with job := j, rows}
  if p.arch.machine == 258 then return order v (← loongShape v p)
  need (p.arch.machine == 243) "unsupported audit machine"
  let observed := observedEdits v p
  let (j,rows) ← if p.arch.mayRelax && p.rows.any (·.code == 20) then do
      let first ← RiscV.padding p.job p.rows observed
      RiscV.GotRelax.direct p.job p.rows (rvDirect v first)
    else pure (p.job,p.rows)
  let actual := observed.filter fun e => rows.any fun r =>
    e.site.owner == r.owner && e.site.offset == r.offset && e.site.code == r.code &&
      e.site.original == r.original
  let edits ← RiscV.padding j rows actual
  need (RiscV.Implicit.stable (RiscV.Implicit.bounds j rows) edits) "RISC-V implicit transfer moved"
  let placed ← RiscV.resize edits j
  return order v {p with job := placed, rows := rows.map (RiscV.moveFixup j edits)}

/-- Revisit widths when a newly discovered address exposes more code.
Each nonterminal pass discovers a contribution. Always start edits in
input coordinates, including on the last pass. -/
def recover (p : InputPlan) (v : View) : Nat → ResultOf (InputPlan × Addresses)
  | 0 => return (← shape v p,v.known)
  | fuel+1 => do
    let q ← shape v p
    let pairs := p.rows.zip q.rows
    let fields := sites q.job.source (oracle q.job.source.input)
    let extra := (pairs.filterMap (fun (src,r) => follow v p q src r) ++
      fields.filterMap (pointer v p q) ++ (powerTable v q).toList).eraseDups
    if extra.isEmpty then return (q,v.known)
    recover p {v with known := extra ++ v.known} fuel

end LinkReference.Arch.Infer
