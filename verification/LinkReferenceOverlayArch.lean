import LinkReferenceOverlayImage
import LinkReferenceArch
import LinkReferenceAArch64
import LinkReferenceRiscVFast
import LinkReferenceArchScript

/-! ROM overlays for AArch64 and RV64. The ordinary stages of these machines
place one section after another, and may shorten instructions or add branch
veneers while they do so. Members of an overlay share their run address.
So keep every instruction at the size that the assembler gave it, and
compute the fields at the addresses of the ROM image. -/
namespace LinkReference.Overlay
open LinkObjects LinkPlan Relr.Elf

/-- The backend without instruction editing. -/
def fixed (arch : Arch.Backend) (objects : List ByteArray) : ResultOf Arch.Backend :=
  match arch.machine with
  | 183 => return AArch64.backend
  | 243 => RiscV.choose objects false
  | _ => throw "OVERLAY requires x86-64, AArch64 or RV64"

private def encode (p : Arch.InputPlan) (l : Layout) (r : Arch.Fixup) : ResultOf (List Site) :=
  if p.arch.machine == 183 then AArch64.encode p.job [] r l
  else RiscV.encode p.arch.ialign p.job p.rows r l

/-- Fill in the instruction fields of a plan with overlays. -/
def finish (p : Arch.InputPlan) : ResultOf Job := do
  need p.frames.isEmpty "OVERLAY cannot hold a program with unwind records"
  if p.arch.machine == 183 then AArch64.checkBranches p.job p.rows
  let some src := p.job.options.script | throw "missing overlay script"
  let some size := headers p.job.options none | throw "missing overlay headers"
  let some plan := Packing.ScriptLayout.replay src p.job size | throw "invalid overlay script placement"
  let rs := allocate none (up (headerSize plan.groups.length)) plan.groups
  let writes := (← p.rows.mapM (encode p (placement p.job rs))).flatten
  let parts := p.job.parts.map fun q =>
    {q with block.sites := q.block.sites ++ writes.filter fun s => s.owner == q.block.id}
  let out := {p.job with parts, source.blocks := parts.map Part.block}
  let live := sites out.source (oracle out.source.input)
  need (writes.all fun s => decide (s ∈ live)) "lost relocation after placement"
  return out

/-- How a script with overlays measures the plan. -/
def target (opt : LinkOptions) (t : Arch.Script.Target) : Arch.Script.Target :=
  if opt.overlayMembers.isEmpty then t else {t with headers := headers opt t.headers, observe := finish}

end LinkReference.Overlay
