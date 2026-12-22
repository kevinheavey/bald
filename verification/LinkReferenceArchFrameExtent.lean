import LinkReferenceArch
import LinkReferenceFrameStream

/-! Recover alternative FDE alignment used by external static linkers.
The only change to a CFA program allowed here is one word of NOPs.
All range and location fixups still use the selected input records. -/
namespace LinkReference.Arch.Frame.Extent
open LinkObjects Relr.Elf Relr.Elf.Objects

scoped instance (a b) : Decidable (Frames.Stream.Preserved a b) := by
  unfold Frames.Stream.Preserved
  infer_instance

/-- Compare opcode streams with the shared zR decoder. Equality does
not depend on the CIE's scaling of advance_loc. The first four payload
bytes are the function range, outside the instruction stream. -/
def resize (r : Record) (size : Nat) : Option Record :=
  let bytes := if size > r.size then r.payload ++ List.replicate 4 0
               else r.payload.take (size-12)
  let out := {r with payload := bytes}
  if 17 ≤ size ∧ out.size = size ∧ bytes.take 4 = r.payload.take 4 ∧
      (∀ u ∈ r.updates, u.offset+u.width ≤ size) ∧
      Frames.Stream.Preserved (r.payload.drop 4) (bytes.drop 4)
  then some out else none

/-- Observe only the record lengths and the order of the known CIEs.
Regenerate the CIE links, code addresses, ranges and all bytes from
the inputs for checking at the recovered placement. -/
private def fit (machine : Nat) (b : ByteArray) (s : Section)
    (records : List Record) : Option (List Record) := do
  guard (s.start+s.size ≤ b.size)
  let mut seen := []
  let mut out := []
  let mut off := 0
  for r in records do
    if !seen.contains r.format then
      guard (off+20 ≤ s.size && Relr.Store.read (bytes b) (s.start+off) 20 == cie machine r.format)
      off := off+20
      seen := r.format :: seen
    guard (off+4 ≤ s.size)
    let size := number b (s.start+off) 4 + 4
    let adjusted ← resize r size
    out := adjusted :: out
    off := off+size
  guard (s.size == off || s.size == off+4)
  return out.reverse

def rebuild (p : InputPlan) (id : Nat) (rs : List Record) (f : Part) : InputPlan :=
  let rows := sequential 0 [] rs
  let stop := endOffset rs
  let body := render p.arch.machine id f.block.object stop rows
  let frame := {body with
    alignment := f.alignment, size := f.size,
    block.sites := body.block.sites.filter fun s => s.offset != stop || f.size != stop}
  let parts := p.job.parts.map fun q => if q.block.id != id then q else frame
  let fields := p.rows.filter (·.owner != id) ++ adjustments id rows
  {p with job := {p.job with parts,source.blocks := parts.map Part.block},rows := fields,frames := rs}

def adjust (p : InputPlan) (b : ByteArray) : ResultOf InputPlan := do
  let first :: _ := p.frames | return p
  let id := first.pc.owner
  let some frame := p.job.parts.find? (·.block.id == id) | return p
  let f ← readInfoFor 8 2 p.arch.machine b
  let some strings := f.sections[sectionNames b]? | return p
  need (strings.kind == 3 && strings.start + strings.size ≤ b.size) "invalid section name table"
  let [sec] := f.sections.toList.filter (fun s =>
    let header := number b 40 8 + s.index*64
    s.kind == 1 && s.flags == 2 &&
      (nameAt b strings (number b header 4)).toOption == some frame.name) | return p
  let align := number b (number b 40 8 + sec.index*64 + 48) 8
  let alignment := if p.arch.machine == 21 && align == 4 then 4 else frame.alignment
  let grouped := (entries p.frames).map fun row => row.2.2
  let some rs := fit p.arch.machine b sec grouped <|> fit p.arch.machine b sec p.frames
    | return p
  -- Preserve any code edits already applied to PC fields and ranges
  -- when the frame layout itself needs no change.
  if sec.size == frame.size && alignment == frame.alignment &&
      rs.map Record.size == grouped.map Record.size then return p
  return rebuild p id rs {frame with alignment,size := sec.size}

end LinkReference.Arch.Frame.Extent
