import LinkReferenceBranchStub
import LinkReferenceLoongArch
import LinkReferencePPC64
import LinkReferenceArchFlow
import LinkReferenceInterior

/-! Conditional branches near the middle of a large contribution can
miss both ends. Put an aligned, guarded stub just before the caller.
The original instruction still owns its condition and link bits. -/
namespace LinkReference.Arch.BranchStub
open LinkObjects LinkPlan Relr.Elf

def branch (power : Bool) (delta : Int) :=
  if power then PPC64.branch 10 0x48000000 delta else LoongArch.branch 66 0x50000000 delta

/-- A local B or BC to the reserved NOP may have no relocation or
symbol left. That path did not necessarily save r2. Absolute branches
cannot be checked from input offsets alone. -/
def avoidsRestore (off pc w : Nat) :=
  let op := w / 67108864
  if op == 16 || op == 18 then
    w%4 ≤ 1 && decide (↑pc + PPC64.branchDelta (if op == 16 then 11 else 10) w ≠ (off : Int))
  else true

def restoreAllowed (p : InputPlan) (part : Part) (off : Nat) :=
  let id := part.block.id
  let inside := fun (x : Int) => decide (↑off ≤ x ∧ x < ↑off+4)
  -- A relocation can select the global entry or a local entry plus
  -- an addend. Test the same displacement that the branch will use.
  let enters := fun (r : Fixup) => (r.winner p.job).any fun d =>
    let x := (d.value : Int) + r.addend
    d.sectionId == id && (inside x || (PPC64.control r.code &&
      (PPC64.skip p.job r).toOption.any (fun n => inside (x+n))))
  -- TOC setup commonly relocates the low half of ADDIS and ADDI.
  -- The upper half still determines whether the word can branch.
  let upper := fun pc hi => hi / 1024 != 16 && hi / 1024 != 18 &&
    p.rows.any (fun r => r.owner == id && r.offset == pc && r.width == 2)
  off%4 == 0 && off+4 ≤ part.size &&
    !(p.job.start.sectionId == id && inside p.job.start.value) &&
    !p.job.source.input.regular.any (fun o => o.defs.any fun d =>
      d.kind == 2 && d.sectionId == id && inside d.value) &&
    !part.labels.any (fun s => inside s.value ||
      (s.kind == 2 && inside (s.value + PPC64.entryOffset s.other))) &&
    !p.rows.any enters && Interior.words part (avoidsRestore off) upper

/-- Relative branches carry no relocation when assembled from literal
words. Neither endpoint may move alone. An unrelocated Power prefix
or LoongArch PC-relative upper word can have an unknown consumer. -/
def safeWord (power : Bool) (size cut pc w : Nat) : Bool := Id.run do
  let op := w / 67108864
  let delta ← if power then do
    if op == 1 then return false
    if op != 16 && op != 18 then return true
    if w%4 ≥ 2 then return false
    pure (PPC64.branchDelta (if op == 16 then 11 else 10) w)
  else do
    if 12 ≤ w/33554432 && w/33554432 ≤ 15 then return false
    if op < 16 || op == 19 || 27 < op then return true
    pure (LoongArch.branchDelta (if op < 19 then 65 else if op < 22 then 66 else 64) w)
  return Interior.fixedDelta size cut pc delta

/-- Keep the ELFv2 global and local entries together. Relocation
41 denotes a PowerPC halfword here. The shared coordinate mapper
interprets its addend as a RISC-V GOT32_PCREL slot displacement. -/
def powerSafe (p : InputPlan) (part : Part) (cut : Nat) :=
  !part.labels.any (fun s => s.kind == 2 && s.value < cut && cut ≤ s.value + PPC64.entryOffset s.other) &&
  !p.rows.any (fun t => t.code == 41 && t.addend != 0 &&
    (t.winner p.job).any (fun d => d.kind == 3 && d.sectionId == part.block.id))

def insert (power : Bool) (p : InputPlan) (part : Part) (r body : Fixup) : ResultOf InputPlan := do
  let id := part.block.id
  let cut := r.offset
  let edge := (Flow.neighbours p.job).find? fun (a,b) => a.part.block.id == id && Flow.adjacent a b
  let next := (edge.map fun (a,b) => Flow.alignment a b).getD 4
  let prefixed := power && p.rows.any (fun t => t.owner == id && t.code == 132)
  let align := max (max next part.alignment) (if prefixed then 64 else 4)
  let n := Packing.roundTo align (4 + body.width)
  let gap : Interior.Gap := ⟨id,cut,n⟩
  need (cut%4 == 0 && gap.allowed p part && (!power || powerSafe p part cut) &&
    Interior.words part (safeWord power part.size cut)) "unsafe interior branch stub"
  let localSite := {r with
    code := localCode+r.code, offset := cut+n, operand := none, addend := ↑cut+4, relax := false}
  -- A very large input alignment can put even the adjacent guard
  -- out of range. Never pass such a row to the leading-stub planner.
  let _ ← if power then PPC64.encode p.job localSite else LoongArch.encode p.job localSite
  let skip ← branch power n
  let job := {p.job with parts := p.job.parts.map fun a => if a.block.id == id then part else a}
  let q ← gap.reserve {p with job} [word id cut skip]
  let dest := {gap.row p.job body with offset := cut+4}
  let rows := q.rows.map fun t =>
    if t.owner == id && t.offset == cut+n then localSite else t
  return {q with rows := rows ++ [dest]}

end LinkReference.Arch.BranchStub
