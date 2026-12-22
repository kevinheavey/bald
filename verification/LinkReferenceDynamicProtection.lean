import LinkReferenceDynamicPlt
import LinkReferencePropertyAudit

/-! Read the GNU_RELRO range from the program headers. A writable
load contains the protection range. Binding mode decides which PLT
words must fit within that range after startup. -/
namespace LinkReference.Dynamic.Protection
open Relr.Mapping Relr.Elf Relr.Dynamic

def contains (h : Segment) (p n : Nat) :=
  h.vaddr ≤ p ∧ p+n ≤ h.vaddr+h.memsz

def placed (now : Bool) (h : Segment) (s : Spot) :=
  if s.chunk.protect now then contains h s.pos s.chunk.size
  else if s.chunk.label == ".got.plt" then
    contains h s.pos 24 ∧ s.pos+24 = h.vaddr+h.memsz
  else if s.chunk.flags == 3 then h.vaddr+h.memsz ≤ s.pos
  else True

def flags (b : ByteArray) (i : Nat) :=
  number b (number b 32 8 + i*56 + 4) 4

def Valid (j : Job) (m : Map) (b : ByteArray) (h : Segment) :=
  let ss := Dir.headers b
  h.kind = 0x6474e552 ∧ ss.filter (·.kind == 0x6474e552) = [h] ∧
  h.vaddr % page = 0 ∧ h.memsz % page = 0 ∧ 0 < h.memsz ∧
  h.offset = h.vaddr ∧ h.memsz = h.filesz ∧
  (∃ t ∈ ss.indexed, t.2 = h ∧ flags b t.1 = 4) ∧
  (∃ t ∈ ss.indexed, t.2.kind = 1 ∧ flags b t.1 = 6 ∧ t.2.vaddr = h.vaddr ∧
    h.filesz ≤ t.2.filesz ∧ t.2.filesz ≤ t.2.memsz) ∧
  (∀ d ∈ ss, d.kind = 2 → contains h d.vaddr d.memsz) ∧
  (∀ s ∈ m, placed j.now h s) ∧
  ∀ i ∈ List.range j.jumps.length,
    let p := PltX86.slot (bases m) i
    if j.now then contains h p 8 else h.vaddr+h.memsz ≤ p

/-- A generated GNU property is visible through both program headers
and the SHT_NOTE row. Check the actual read-only mapping as well. -/
def Published (j : Job) (b : ByteArray) :=
  ∃ p ∈ (PropertyAudit.program j.properties b).toOption,
    p.isSome = !j.properties.isEmpty ∧
    (p.isSome = true → (PropertyAudit.directoryRow b p 3 11).toOption = some ())

def Relro (j : Job) (m : Map) (b : ByteArray) :=
  if j.output.relro then ∃ h ∈ Dir.headers b, Valid j m b h
  else ∀ h ∈ Dir.headers b, h.kind ≠ 0x6474e552

def Matches (j : Job) (m : Map) (b : ByteArray) := Published j b ∧ Relro j m b

instance (j b) : Decidable (Published j b) := by unfold Published; infer_instance

instance (j m b) : Decidable (Relro j m b) := by
  unfold Relro Valid placed contains
  infer_instance

instance (j m b) : Decidable (Matches j m b) := by unfold Matches; infer_instance

def check (j : Job) (m : Map) (b : ByteArray) : Except String (PLift (Matches j m b)) :=
  if h : Published j b then
    if r : Relro j m b then .ok ⟨h,r⟩ else .error "GNU_RELRO coverage differs"
  else .error "GNU property mapping or contents differ"

end LinkReference.Dynamic.Protection
