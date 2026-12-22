import LinkReferenceLoongArch
import LinkReferenceRiscV
import LinkReferenceStripped

/-! Recover the base of a contribution from a label or incoming
reference whose offset can change during RISC-V relaxation. -/
namespace LinkReference.Arch.Infer
open LinkObjects LinkPlan LinkObjects.Hints Relr.Elf Relr.Mapping

structure View where
  file : ByteArray
  loads : List Segment
  known : Addresses
  candidates : List RiscV.Edit

def View.read (v : View) (pc width : Nat) : Option Nat := do
  let off ← mapRange v.loads v.file.size pc width
  return number v.file off width

def View.pc (v : View) (r : Fixup) : Option Nat := do
  return (← v.known.lookup r.owner) + r.offset

/-- Inspect only eligible instructions. A full-width upper keeps its
opcode and register. The audit independently re-encodes every word. -/
def View.width (v : View) (e : RiscV.Edit) (pc : Nat) : Option Nat := do
  let r := e.site
  if LoongArch.canShorten r then
    let w ← v.read pc 4
    if LoongArch.isCall r.code then
      return if w/67108864 == 20 || w/67108864 == 21 then 4 else 8
    return if w/33554432 == 12 then 4 else 8
  let w ← v.read pc 2
  if w &&& 0xe003 == 0x4001 then
    if r.code == 24 then return 2
    if r.code == 23 && e.kept == 0 then return 0
  -- Either the original LD or the direct ADDI still occupies four
  -- bytes. Check the full instruction after choosing the placement.
  if r.code == 24 && w%4 == 3 then return 4
  let op := if r.code == 26 then 0x6001 else 0xa001
  if (e.kept == 2 || RiscV.compressible r) && w &&& 0xe003 == op then return 2
  if e.kept == 0 && [3,0x13,0x1b,0x23].contains (w%128) then return 0
  -- A deleted high can expose a save or arithmetic instead of
  -- the first low. The auditor still checks every literal byte.
  if e.kept == 0 && e.lows.min?.any (· > r.offset+4) then
    let inst ← v.read pc (if w % 4 == 3 then 4 else 2)
    let c := r.flags % 2 == 1
    let rd := r.original / 128 % 32
    -- A hoisted LUI may be followed immediately by the first
    -- transfer of its checked loop. The final edge checks use the
    -- observed target, including after any call shortening.
    if r.code == 26 && ([0x63,0x6f,0x17].contains (w%128) ||
        (c && [0xa001,0xc001,0xe001].contains (w &&& 0xe003)) ||
        RiscV.Flow.literal r inst == .next) then return 0
    if RiscV.stackSave c rd inst || RiscV.Arithmetic.independent c rd inst then return 0
  if r.width == 8 && w%128 == 0x6f then return 4
  guard (w%4096 == r.original%4096)
  return r.width

/-- A candidate contains the maximum possible saving. Mandatory
alignment may restore some or all of its input reservation. -/
def choices (p : InputPlan) : List RiscV.Edit := Id.run do
  if p.arch.machine == 258 then
    let ordered := p.rows.mergeSort fun a b => a.offset ≤ b.offset
    return ordered.filterMap fun r =>
      if r.code == 43 then some {site := r, kept := 0}
      else if p.arch.mayRelax then LoongArch.candidate p.job p.rows r
      else none
  if p.arch.machine != 243 then return []
  let rows := if p.arch.mayRelax then RiscV.GotRelax.rows p.job p.rows (fun _ => true) true else p.rows
  let ordered := rows.mergeSort fun a b => a.offset ≤ b.offset
  return ordered.filterMap fun r =>
    if r.code == 43 then some {site := r, kept := 0}
    else if p.arch.mayRelax then RiscV.opportunity p.job rows p.arch.mayUseGP r
    else none

def View.kept (v : View) (e : RiscV.Edit) (base off : Nat) : Option Nat :=
  if e.site.code == 43 then some (RiscV.needed off (RiscV.boundary e.site.width))
  else v.width e (base+off)

def View.removed (v : View) (base : Nat) : List RiscV.Edit → Nat → Option Nat
  | [], n => some n
  | e :: es, n => do
    let kept ← v.kept e base (e.site.offset - n)
    guard (e.kept ≤ kept && kept ≤ e.site.width)
    v.removed base es (n + (e.site.width - kept))

def firstIndex (off addr k : Nat) := (addr - off + (k - 1)) / k
def endIndex (off addr k gain : Nat) := (addr - (off - gain)) / k + 1

/-- Try only aligned bases between the full and maximally shortened
offset. The number of probes is bounded by the possible savings in
the input, independently of the candidate ELF's virtual addresses. -/
def View.baseFor (v : View) (p : InputPlan) (owner off addr : Nat) : Option Nat := do
  if v.candidates.isEmpty || off == 0 then return addr - off
  let es := v.candidates.filter (RiscV.before owner off)
  if es.isEmpty then return addr - off
  let part ← p.job.parts.find? (·.block.id == owner)
  let k := max 1 part.alignment
  for i in [firstIndex off addr k : endIndex off addr k (RiscV.saving es)] do
    let base := i*k
    if let some saved := v.removed base es 0 then
      if base + (off-saved) == addr then return base
  none

/-- Revisit optional widths as soon as the owner becomes known.
Recompute mandatory padding again during validation. -/
def observedEdits (v : View) (p : InputPlan) : List RiscV.Edit := Id.run do
  if !p.arch.mayRelax then return []
  let mut seen : List RiscV.Edit := []
  let mut edits := []
  for e in v.candidates do
    let r := e.site
    let some base := v.known.lookup r.owner | continue
    let off := RiscV.shift seen r.owner r.offset
    let some kept := v.kept e base off | continue
    if kept < r.width then
      seen := {e with kept} :: seen
      if r.code != 43 then edits := {e with kept} :: edits
  return edits

end LinkReference.Arch.Infer
