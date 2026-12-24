import LinkReferenceRuntimeImage
import LinkReferenceStripped
import LinkReferenceNoteAudit
import LinkAudit

/-! Independently recover a variant-II TLS block. A .tbss address
can overlap ordinary storage in the ELF virtual address space. It
names bytes in the per-thread copy, so only .tdata needs a PT_LOAD. -/
namespace LinkReference.Tls.Audit
open LinkObjects LinkResolve LinkPlan Relr.Elf Relr.Mapping
open Relr.Dynamic.TlsLayout

abbrev Template := Option Mir.Header

def pointer (h : Template) := (h.map Mir.threadPointer).getD 0
def start (h : Template) := (h.map Mir.Header.vaddr).getD 0
def file (h : Template) := (h.map Mir.Header.offset).getD 0

def headerRows (b : ByteArray) :=
  ((loads b).filter (·.segment.kind == 7)).map fun p =>
    let s := p.segment
    (p.flags,Mir.Header.mk s.vaddr p.physical s.offset s.filesz s.memsz p.align)

def extract (b : ByteArray) : ResultOf Template := do
  need (Stripped.bounded b) "missing TLS program headers"
  match headerRows b with
  | [] => return none
  | [(4,h)] => return some h
  | _ => throw "expected one read-only PT_TLS"

def PartFits (h : Mir.Header) (l : Layout) (p : Part) :=
  let t := atId l p.block.id
  t ∈ l ∧ t.address % max 1 p.alignment = 0 ∧ max 1 p.alignment ∣ h.align ∧
  h.vaddr ≤ t.address ∧ t.address+p.size ≤ h.vaddr+h.memsz ∧
  (if p.zeroFill then h.vaddr+h.filesz ≤ t.address else
    t.address+p.size ≤ h.vaddr+h.filesz ∧ t.file = h.offset + (t.address-h.vaddr))

def Extent (h : Mir.Header) (l : Layout) (ps : List Part) :=
  (∃ p ∈ ps, (atId l p.block.id).address = h.vaddr) ∧
  (∃ p ∈ ps, (atId l p.block.id).address+p.size = h.vaddr+h.memsz) ∧
  (h.filesz = 0 ∨ ∃ p ∈ ps, p.zeroFill = false ∧
    (atId l p.block.id).address+p.size = h.vaddr+h.filesz) ∧
  (∀ p ∈ ps, PartFits h l p) ∧ ps.Pairwise (fun p q =>
    (atId l p.block.id).address+p.size ≤ (atId l q.block.id).address ∨
    (atId l q.block.id).address+q.size ≤ (atId l p.block.id).address)

def Valid (b : ByteArray) (ps : List Part) (l : Layout) (block : Template) (physical : Option Nat)
    (scriptAlign : Nat) :=
  headerRows b = block.toList.map (fun h => (4,h)) ∧
  match block with
  | none => ps.isEmpty = true
  | some h =>
    physical.getD h.vaddr = h.paddr ∧ 0 < h.align ∧ h.align = 2^h.align.log2 ∧
    h.align = max scriptAlign ((ps.map (fun p => max 1 p.alignment)).foldl max 1) ∧
    h.filesz ≤ h.memsz ∧ h.vaddr+h.memsz+(h.align-1) < Mir.limit ∧ Mir.threadPointer h < 2^47 ∧
    (h.filesz = 0 ∨ mapRange (segments b) b.size h.vaddr h.filesz = some h.offset) ∧
    Extent h l ps

instance (b ps l block physical scriptAlign) : Decidable (Valid b ps l block physical scriptAlign) := by
  cases block <;> unfold Valid <;> simp only [Option.toList] <;>
    first | infer_instance | unfold Extent PartFits; infer_instance

/-- What a program needs of the block. `Valid` describes the smallest one, as the reference
makes it. A linker can also leave room in it for others: with --gc-sections GNU ld keeps a
section that only a note refers to, and LLD writes a header for a section without contents.
An empty part needs no place. -/
structure Serves (b : ByteArray) (ps : List Part) (l : Layout) (block : Template) : Prop where
  rows : headerRows b = block.toList.map (fun h => (4,h))
  absent : block = none → ∀ p ∈ ps, p.size = 0
  physical : ∀ h ∈ block, h.paddr = h.vaddr
  power : ∀ h ∈ block, 0 < h.align ∧ h.align = 2^h.align.log2
  /-- The thread pointer is the aligned end of the block. -/
  room : ∀ h ∈ block, h.filesz ≤ h.memsz ∧ h.vaddr+h.memsz+(h.align-1) < Mir.limit ∧ Mir.threadPointer h < 2^47
  mapped : ∀ h ∈ block, h.filesz = 0 ∨ mapRange (segments b) b.size h.vaddr h.filesz = some h.offset
  fits : ∀ h ∈ block, ∀ p ∈ ps, 0 < p.size → PartFits h l p
  apart : ps.Pairwise fun p q => 0 < p.size → 0 < q.size →
    (atId l p.block.id).address+p.size ≤ (atId l q.block.id).address ∨
    (atId l q.block.id).address+q.size ≤ (atId l p.block.id).address

theorem Valid.serves {b ps l block} (ok : Valid b ps l block none 1) : Serves b ps l block := by
  obtain ⟨rows,rest⟩ := ok
  cases block with
  | none =>
    have none_ : ps = [] := List.isEmpty_iff.mp rest
    subst none_
    exact ⟨rows,by simp,by simp,by simp,by simp,by simp,by simp,.nil⟩
  | some h =>
    obtain ⟨same,pos,power,_,size,width,low,mapped,_,_,_,fits,apart⟩ := rest
    refine ⟨rows,by simp,?_,?_,?_,?_,?_,apart.imp fun h _ _ => h⟩ <;> rintro _ ⟨⟩
    · exact same.symm
    · exact ⟨pos,power⟩
    · exact ⟨size,width,low⟩
    · exact mapped
    · exact fun p mem _ => fits p mem

def withParts (j : Job) (ps : List Part) (h : Template) : Job :=
  let blocks := ps.map (lowerBlock (lookup j.source.input) (pointer h) ∘ Part.block)
  {j with parts := ps, source := {j.source with blocks, gc := false}}

def code (j : Job) (h : Template) := withParts j j.parts h

/-- STT_TLS values in the output symbol table are module-relative.
Restore the virtual coordinate only after checking the symbol's
section, type, extent and template offset. A producer can keep the name
of a resolved helper as an undefined row. The module base names no
storage, and each linker gives its row a different value. -/
def symbols (b : ByteArray) (h : Template) (kind : Nat := 2) : ResultOf Objects.FileInfo := do
  let f ← Objects.readInfoAs 8 kind b
  let mut tls := #[]
  for s in f.symbols do
    if s.kind != 6 || (s.sect == 0 && s.value == 0 && s.size == 0) ||
      (s.name == LinkReserved.ascii "_TLS_MODULE_BASE_" && s.size == 0) then continue
    let some sec := f.sections[s.sect]? | throw "missing output TLS section"
    let some hdr := h | throw "STT_TLS without PT_TLS"
    let base := number b (number b 40 8+64*sec.index+16) 8
    let v := start h + s.value
    need (s.sect != 0 && sec.flags &&& 0x407 == 0x403 && base ≥ hdr.vaddr &&
      base ≤ v && v+s.size ≤ base+sec.size && base+sec.size ≤ hdr.vaddr+hdr.memsz)
      "misplaced TLS symbol"
    if sec.kind == 1 then
      need (base+sec.size ≤ hdr.vaddr+hdr.filesz && sec.start == hdr.offset + (base-hdr.vaddr))
        "misplaced TLS initializer"
    else
      need (sec.kind == 8 && hdr.vaddr+hdr.filesz ≤ base) "misplaced zero-fill TLS section"
    tls := tls.push {s with value := v}
  return {f with symbols := tls}

/-- In stripped mode follow relocated field values, including TPOFF.
When symbols are present they must agree with all recovered hints. -/
def locate (j sections : Job) (ps : List Part) (h : Template) (b : ByteArray) (stripped : Bool) :
    ResultOf Layout := do
  PropertyAudit.verify j b stripped
  let anchors := (← NoteAudit.hints j b stripped) ++ Stripped.scripted sections b
  let body := code j h
  -- A .tdata initializer can contain the only pointer to ordinary
  -- storage. Propagate through the complete graph before partitioning.
  let all := withParts j (j.parts ++ ps) h
  let segs := segments b
  let discover := Hints.propagate all b segs all.parts.length
  let seed := discover (Stripped.seed body b ++ anchors)
  let some entry := if stripped then StartupAudit.extend sections b segs discover seed else some seed
    | throw "cannot recover runtime startup fragments"
  let placed ← if stripped then do
      let some l := j.parts.mapM (Stripped.base segs entry) | throw "unlocated runtime code"
      pure (l ++ j.absoluteBases)
    else LinkObjects.placementsFor body sections b [] entry
  if ps.isEmpty then return placed
  let hints := if stripped then entry else discover ((placed.map fun p => (p.id,p.address)) ++ anchors)
  let table ← if stripped then pure none else some <$> symbols b h
  let positions ← ps.mapM fun p => do
    let hint := hints.lookup p.block.id
    let known ← match table with
      | some f => labelBase all p f hint
      | none => pure hint
    let some pos := known | throw "unlocated TLS contribution"
    return Base.mk p.block.id pos (file h + (pos-start h))
  return positions ++ placed

end LinkReference.Tls.Audit
