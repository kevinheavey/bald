import LinkReferenceHeaders

/-! Check a candidate's GNU properties against the selected input objects.
The program headers alone must account for the note in a stripped image.
A full image must also publish the same extent in the section directory. -/
namespace LinkReference.PropertyAudit
open LinkObjects Relr.Elf Relr.Elf.Objects Relr.Mapping

def property (p : Program) := p.segment.kind == 0x6474e553

def isNote (p : Program) := p.segment.kind == 4

def gnuNote (b : ByteArray) (p : Program) :=
  let s := p.segment
  isNote p && s.filesz ≥ 16 && s.offset + 16 ≤ b.size &&
    number b s.offset 4 == 4 && number b (s.offset+8) 4 == 5 &&
    number b (s.offset+12) 4 == 0x00554e47

def covers (s : Segment) (p : Program) :=
  let h := p.segment
  isNote p && p.flags == 4 && p.align == 8 && h.offset == s.offset &&
    h.vaddr == s.vaddr && h.filesz == s.filesz && h.memsz == s.memsz

/-- `shared` is `LinkOptions.sharedCode`: the load can be that of the code. -/
def Valid (b : ByteArray) (p : Program) (shared : Bool := false) : Prop :=
  let s := p.segment
  p.flags = 4 ∧ p.align = 8 ∧ s.vaddr % 8 = 0 ∧ s.memsz = s.filesz ∧
    mapRange (segments b) b.size s.vaddr s.filesz = some s.offset ∧
    ((loads b).filter (covers s)).length = 1 ∧ ((loads b).filter (gnuNote b)).length = 1 ∧
    ∃ h ∈ loads b, h.segment.kind = 1 ∧ (h.flags = 4 ∨ shared = true ∧ h.flags = 5) ∧ h.segment.vaddr ≤ s.vaddr ∧
      s.vaddr+s.memsz ≤ h.segment.vaddr+h.segment.filesz

instance (b : ByteArray) (p : Program) (shared : Bool) : Decidable (Valid b p shared) := by
  unfold Valid
  infer_instance

def program (rows : LinkProperty.Rows) (b : ByteArray) (machine : Nat := 62) (shared : Bool := false) : ResultOf (Option Segment) := do
  need (Stripped.bounded b) "invalid program table extent"
  let ps := loads b
  let props := ps.filter property
  if rows.isEmpty then
    need (props.isEmpty && !ps.any (gnuNote b)) "unexpected GNU property note"
    return none
  let [p] := props | throw "missing or duplicate GNU property segment"
  need (decide (Valid b p shared)) "invalid GNU property mapping"
  let s := p.segment
  let actual ← LinkProperty.decode b s.offset s.filesz machine
  need (actual == rows) "GNU property mismatch"
  return some s

def directoryRow (b : ByteArray) (span : Option Segment) (kind : Nat := 2)
    (tableKind : Nat := 2) (machine : Nat := 62) : ResultOf Unit := do
  let f ← readInfoFor 8 kind machine b tableKind
  if span.isNone && !f.sections.any (·.kind == 7) then return ()
  let some strings := f.sections[sectionNames b]? | throw "missing output section names"
  need (strings.kind == 3 && strings.start + strings.size ≤ b.size) "invalid output section names"
  let off := fun i => number b 40 8 + 64 * i
  let notes ← f.sections.toList.filterM fun s => do
    let name ← nameAt b strings (number b (off s.index) 4)
    return name == LinkProperty.name
  let some p := span | return ← need notes.isEmpty "unexpected GNU property section"
  let [s] := notes | throw "missing or duplicate GNU property section"
  need (s.kind == 7 && s.flags == 2 && s.link == 0 && s.info == 0 && s.stride == 0 &&
    s.start == p.offset && s.size == p.filesz && number b (off s.index + 16) 8 == p.vaddr &&
    number b (off s.index + 48) 8 == 8) "invalid GNU property section"

def verify (j : Job) (b : ByteArray) (stripped : Bool) (kind : Nat := 2)
    (machine : Nat := 62) : ResultOf Unit := do
  let span ← program j.propertyRows b machine j.options.sharedCode
  if !stripped then directoryRow b span kind (machine := machine)

end LinkReference.PropertyAudit
