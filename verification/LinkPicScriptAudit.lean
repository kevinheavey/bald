import LinkPicAuditPie
import LinkPicRuntime
import LinkReferenceFrameStream

/-! A scripted PIE may enter the linked-in relocation bootstrap instead
of the user entry point expected by an external loader. Recover this
case from the script and all of the generated sections. A stripped
candidate need only retain bytes up to the last initialized load. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkLayout Relr.Elf

/-- The section table and its four header fields are removable. Never
drop the program table, the entry, gap bytes or any relocation field. -/
def Resident (p : Plan) (b : ByteArray) :=
  Stripped.bounded b = true ∧ b.size ≤ Relr.Mapping.limit ∧
  (∀ h ∈ loads b, h.segment.kind = 1 → h.segment.filesz ≠ 0 →
    h.segment.offset + h.segment.filesz ≤ b.size) ∧
  p.dir.RuntimeHeader b ∧ (∀ c ∈ p.dir.fill, number b c.pos c.width = c.val) ∧ Valid (p.image b)

instance (p b) : Decidable (Resident p b) := by unfold Resident; infer_instance

def bootstrap (opts : Options) (r : Request) (b : ByteArray) (stripped : Bool) :=
  match prepare opts r with
  | .error _ => false
  | .ok x => (if stripped then decide (Resident x.plan b) else x.plan.check b) && x.verified b

theorem resident {opts : Options} {r : Request} {b : ByteArray}
    (ok : bootstrap opts r b true) :
    ∃ x, prepare opts r = .ok x ∧ Resident x.plan b ∧ x.verified b := by
  unfold bootstrap at ok
  split at ok
  · contradiction
  rename_i x ready
  obtain ⟨read,verified⟩ := (Bool.and_eq_true ..).mp ok
  exact ⟨x,ready,of_decide_eq_true read,verified⟩

/-- Replay the producer before trying the external layout. Only an
exact match can select this path: resolving an assignment may create
the bootstrap, and a range retry can restore a GOT slot. An external
image keeps its own header size and requested relaxation mode. -/
def scripted (opt : LinkOptions) (lower : LinkOptions → ResultOf Request)
    (opts : Options) (b : ByteArray) (stripped : Bool) : ResultOf Request := do
  if opt.script.isSome then
    if let .ok (r,selected) := Pic.scripted opt none lower opts then
      if bootstrap selected r b stripped then return r
  let (r,selected) ← Pic.scripted opt (some (Packing.ScriptLayout.tableSize b)) lower opts
  let _ ← pie (← input r) b selected.relax selected.pack stripped
  return r

/-- A runtime PIE can compact unwind records and include a TLS
template. Recover the index through PT_GNU_EH_FRAME on both paths.
Even a sectionless image must supply the original live ranges. -/
def RuntimeView (x : Combined.Image) (b : ByteArray) (stripped : Bool)
    (s : Frames.Stream.Snapshot) :=
  (if stripped then Resident x.image.plan b else x.image.plan.check b = true) ∧
  DynamicMapped (loads b) ∧ x.image.verified b = true ∧ Unwind.Consistent x.ranges s.tables

instance (x b stripped s) : Decidable (RuntimeView x b stripped s) := by
  unfold RuntimeView
  infer_instance

def runtimePie (opts : Options) (r : Request) (b : ByteArray) (stripped : Bool) : ResultOf Unit := do
  let x ← Combined.prepare opts r
  let s ← Frames.Stream.read b x.ranges.length
  need (decide (RuntimeView x b stripped s)) "invalid scripted runtime PIE"

theorem runtime_checked {opts : Options} {r : Request} {b : ByteArray} {stripped : Bool}
    (ok : runtimePie opts r b stripped = .ok ()) :
    ∃ x s, Combined.prepare opts r = .ok x ∧ Frames.Stream.read b x.ranges.length = .ok s ∧
      RuntimeView x b stripped s := by
  obtain ⟨x,ready,more⟩ := bind_read ok
  obtain ⟨s,read,checkedView⟩ := bind_read more
  exact ⟨x,s,ready,read,of_decide_eq_true (checked checkedView)⟩

end LinkReference.Pic.Audit
