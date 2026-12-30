import LinkReferencePropertyAudit
import LinkReferenceStripped

/-! A PT_NOTE can span several output sections. Locate contributions
only at record boundaries in mapped, read-only note segments. A stripped
audit never needs to consult the section directory. -/
namespace LinkReference.NoteAudit
open LinkObjects Relr.Elf Relr.Elf.Objects Relr.Mapping Packing

structure Start where
  pos : Nat
  addr : Nat
  stop : Nat

/-- `shared` is `LinkOptions.sharedCode`: the load can be that of the code. -/
def mapped (b : ByteArray) (p : Program) (shared : Bool := false) :=
  let s := p.segment
  p.flags == 4 && p.align == 4 && s.filesz == s.memsz &&
    s.offset % 4 == 0 && s.vaddr % 4 == 0 &&
    mapRange (segments b) b.size s.vaddr s.filesz == some s.offset &&
    (loads b).any fun h => h.segment.kind == 1 && (h.flags == 4 || (shared && h.flags == 5)) &&
      h.segment.vaddr ≤ s.vaddr && s.vaddr+s.filesz ≤ h.segment.vaddr+h.segment.filesz

def starts (b : ByteArray) (p : Program) (shared : Bool := false) : ResultOf (List Start) := do
  let s := p.segment
  if s.kind != 4 || p.align != 4 then return []
  need (mapped b p shared) "invalid read-only PT_NOTE mapping"
  let stop := s.offset+s.filesz
  let mut pos := s.offset
  let mut rows := []
  for _ in [:s.filesz/12] do
    if pos == stop then break
    need (LinkNote.record b pos stop) "malformed PT_NOTE record"
    rows := ⟨pos,s.vaddr+(pos-s.offset),stop⟩ :: rows
    pos := LinkNote.next b pos
  need (pos == stop) "truncated PT_NOTE record"
  return rows.reverse

def directory (b : ByteArray) (f : FileInfo) (g : Group) (size : Nat) : ResultOf (Nat × Nat) := do
  let some strings := f.sections[sectionNames b]? | throw "missing note section names"
  need (strings.kind == 3 && strings.start+strings.size ≤ b.size) "invalid note section names"
  let off := fun i => number b 40 8 + 64*i
  let matchesName ← f.sections.toList.filterM fun s => do
    return (← nameAt b strings (number b (off s.index) 4)) == g.name
  let [s] := matchesName | throw "missing or duplicate note section"
  need (LinkNote.valid b s && s.size == size) "invalid note section"
  return (s.start,number b (off s.index+16) 8)

/-- A producer can relocate a descriptor. Match the fixed bytes here
and let the image verifier check each relocated field at this address. -/
def matchesAt (g : Group) (b : ByteArray) (start : Nat) : Bool := Id.run do
  let mut pos := start
  for p in g.parts do
    for a in p.block.sites do
      if a.kind == .literal && bytes b (pos+a.offset) != a.addend.toNat then return false
    pos := pos+p.size
  return true

/-- A row can identify at most one input range. Never use the same copy
of a repeated note to account for two different groups. -/
def hints (j : Job) (b : ByteArray) (stripped : Bool) (kind : Nat := 2) : ResultOf Hints.Addresses := do
  if !j.parts.any (·.note) then return []
  let groups ← match j.options.script with
    | none => pure (ordinary (j.parts.filter (·.note)))
    | some src => do
      let some p := ScriptLayout.replay src j (ScriptLayout.tableSize b) | throw "invalid note placement"
      pure (p.groups.filter (·.first.note))
  need (Stripped.bounded b) "invalid program table extent"
  let rows := (← (loads b).mapM (starts b · j.options.sharedCode)).flatten
  let info ← if stripped then pure none else some <$> readInfoAs 8 kind b
  let mut used := []
  let mut anchors := []
  for (g,size) in (groups.map fun g => (g,(g.parts.map Part.size).sum)).mergeSort (fun a b => b.2 ≤ a.2) do
    let expected ← info.mapM fun f => directory b f g size
    let some x := rows.find? (fun r =>
      g.requested.all (· == r.addr) && expected.all (· == (r.pos,r.addr)) && r.pos+size ≤ r.stop &&
      used.all (fun (lo,hi) => hi ≤ r.pos || r.pos+size ≤ lo) &&
      matchesAt g b r.pos) | throw "missing mapped note"
    used := (x.pos,x.pos+size) :: used
    let mut addr := x.addr
    for p in g.parts do
      anchors := (p.block.id,addr) :: anchors
      addr := addr+p.size
  return anchors

end LinkReference.NoteAudit
