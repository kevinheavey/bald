import LinkHints
import LinkReferenceRuntime

/-! Recover a placement from the entry address and address-bearing
fields alone. No section directory, symbol table or reference layout
is used. As with the label-based audit, a proposed placement must still
pass the independent loader and byte checks. -/
namespace LinkReference.Stripped
open LinkPlan LinkObjects LinkObjects.Hints Relr.Elf Relr.Mapping

def seed (j : Job) (b : ByteArray) : Addresses :=
  [(j.start.sectionId,number b 24 8 - j.start.value)]

def known (j : Job) (b : ByteArray) :=
  propagate j b (segments b) j.parts.length (seed j b)

/-- Empty inputs need only an address. For a nonempty NOBITS part the file coordinate denotes the end of the
containing segment's initialized bytes, as in the label-based audit. -/
def base (ps : List Segment) (xs : Addresses) (p : Part) : Option Base := do
  let a ← xs.lookup p.block.id
  if p.size = 0 then return ⟨p.block.id,a,0⟩
  let seg ← ps.find? (resident a)
  let pos := if p.zeroFill then seg.offset + seg.filesz else translate seg a
  return ⟨p.block.id,a,pos⟩

/-- Check the program table extent before traversing it. -/
def bounded (b : ByteArray) : Bool :=
  decide (64 ≤ b.size ∧ number b 54 2 = 56 ∧ 64 ≤ number b 32 8 ∧
    number b 32 8 + 56 * number b 56 2 ≤ b.size ∧
    0 < number b 56 2 ∧ 56 * number b 56 2 ≤ 65536)

def placements (j : Job) (b : ByteArray) : Option Layout :=
  if bounded b then do
    let bases ← j.parts.mapM (base (segments b) (known j b))
    return bases ++ j.absoluteBases
  else none

/-- A script sets the address even when the only incoming reference
names a script symbol instead of an input label. Use these hints for
otherwise unlocated parts. All the usual load and byte checks follow. -/
def scripted (j : Job) (b : ByteArray) : Addresses := Id.run do
  let some src := j.options.script | return []
  let some p := Packing.ScriptLayout.replay src j (Packing.ScriptLayout.tableSize b) | return []
  return p.groups.flatMap fun g =>
    (Packing.place (g.requested.getD 0) g.parts g.padding).map fun x => (x.part.block.id,x.addr)

/-- A caller can address an entire named section through its endpoints.
The range resolver computes these extra seeds from live relocated fields.
They have to pass the same independent load and byte checks. -/
def anchored (j : Job) (b : ByteArray) (notes : Addresses) : Option Layout :=
  if notes.isEmpty && j.options.markers.isEmpty && j.options.script.isNone then placements j b
  else if bounded b then do
    let ps := segments b
    let xs := propagate j b ps j.parts.length (seed j b ++ j.options.hints ++ notes)
    let bases ← j.parts.mapM (base ps (xs ++ scripted j b))
    return bases ++ j.absoluteBases
  else none

def audit (j : Job) (b : ByteArray) : ResultOf Layout := do
  let some l := placements j b | throw "cannot locate every contribution from the entry point"
  if verifyAt j l b then return l
  else throw "observed bytes or load map do not implement current source"

end LinkReference.Stripped
