import LinkReferenceFrameStream
import LinkReferenceRuntimeImage

/-! Replay a runtime placement script using the candidate's program
header count and the actual lengths of the compact unwind sections.
Neither file offsets nor input liveness come from the script. -/
namespace LinkReference.Frames.Audit.Script
open LinkObjects LinkPlan Relr.Elf Packing

/-- Sizing the frame stream as emitted matters when a following
script expression uses SIZEOF(.eh_frame) or the location counter. -/
def region (regions : Stream.Regions) (p : Part) : Table :=
  if ScriptLayout.frameIndex p then regions.index else regions.frame

def part (r : Option Stream.Regions) (p : Part) :=
  match r with
  | none => p
  | some ranges => if p.block.unwind then {p with size := (region ranges p).size} else p

def measured (j : Job) (r : Option Stream.Regions) :=
  {j with parts := j.parts.map (part r)}

/-- Use the same measurement for generated words and symbol assignments
as for checking the final script. Ignore all output section headers. -/
def observe (candidate : Option ByteArray) (r : Request) : ResultOf Job := do
  let some b := candidate | return ← Runtime.observe r
  if r.options.script.isNone then return ← Runtime.observe r
  let (j,files) ← Runtime.input r
  let x ← Runtime.ScriptFrames.reserve j files
  let ranges := (← Stream.read b x.records.length).regions
  return measured x.job ranges

/-- TLS uses the restored template coordinate. For synthetic contributions
use PT_GNU_EH_FRAME and its signed stream pointer directly. -/
def address (r : Option Stream.Regions) (l : Layout) (p : Part) :=
  match r with
  | some ranges => if p.block.unwind then (region ranges p).address else (atId l p.block.id).address
  | none => (atId l p.block.id).address

def Matches (r : Option Stream.Regions) (l : Layout) (g : Packing.Group) :=
  (∀ p ∈ g.parts, p.block.unwind = true → Runtime.ScriptFrames.whole g = true) ∧
    ∀ a ∈ g.requested, ∀ x ∈ place a g.parts g.padding, address r l x.part = x.addr

/-- TLS uses the physical address of its first output. The compact
unwind index is a single output with its own program header. -/
def auxiliary (j : Job) (r : Option Stream.Regions) (b : ByteArray)
    (test : Part → Bool) : Option Nat := do
  let src ← j.options.script
  guard (src.contains "AT")
  let p ← ScriptLayout.replay src (measured j r) (ScriptLayout.tableSize b)
  let g ← p.groups.find? fun g => test g.first
  g.load

def tlsLoad (j : Job) (r : Option Stream.Regions) (b : ByteArray) :=
  auxiliary j r b fun p => isTls p.flags

/-- Output alignment can exceed every input's alignment. Recover
the requirement from the script, independent of the ELF section table. -/
def tlsAlignment (j : Job) (r : Option Stream.Regions) (b : ByteArray) : Nat := Id.run do
  let some src := j.options.script | return 1
  let some p := ScriptLayout.replay src (measured j r) (ScriptLayout.tableSize b) | return 1
  return p.groups.foldl (fun a g => if isTls g.first.flags then max a g.align else a) 1

def Correct (j : Job) (r : Option Stream.Regions) (l : Layout) (b : ByteArray) :=
  ∀ src ∈ j.options.script,
    let result := ScriptLayout.replay src (measured j r) (ScriptLayout.tableSize b)
    (PhysicalAt (measured j r) (loads b) (ScriptLayout.tableSize b) ∧
     ScriptFill.Matches (measured j r) (loads b) b) ∧
    (∀ h ∈ loads b, h.segment.kind = 0x6474e550 →
      h.physical = (auxiliary j r b ScriptLayout.frameIndex).getD h.segment.vaddr ∧
      ∀ p ∈ result, ∀ g ∈ p.groups, ScriptLayout.frameIndex g.first → h.align = g.align) ∧
    (j.parts.any (·.block.unwind)) = r.isSome ∧
      result.isSome = true ∧ ∀ p ∈ result, ∀ g ∈ p.groups, Matches r l g

instance (j r l b) : Decidable (Correct j r l b) := by
  unfold Correct Matches
  infer_instance

end LinkReference.Frames.Audit.Script
