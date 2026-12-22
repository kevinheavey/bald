import LinkPicAuditPie
import LinkPicScript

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
  (∀ c ∈ p.dir.head, c.pos ∉ [40,58,60,62] → number b c.pos c.width = c.val) ∧
  (∀ c ∈ p.dir.fill, number b c.pos c.width = c.val) ∧ Valid (p.image b)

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

end LinkReference.Pic.Audit
