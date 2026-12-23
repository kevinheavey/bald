import LinkReferenceOverlayImage

/-! Read the physical and virtual maps together. Recovering by VMA
alone would let a second member silently stand in for the first. -/
namespace LinkReference.Overlay
open LinkObjects LinkPlan Relr.Elf Relr.Elf.Objects
open Packing (Region OutputSection)

/-- A ROM program header is both a source range and a destination. -/
def Same (p q : Program) :=
  p.segment = q.segment ∧ p.flags = q.flags ∧ p.align = q.align ∧ p.physical = q.physical

instance (p q) : Decidable (Same p q) := by unfold Same; infer_instance

theorem Same.eq {p q : Program} (h : Same p q) : p = q := by
  cases p; cases q
  simp only [Same] at h
  simp [h.1,h.2.1,h.2.2.1,h.2.2.2]

/-- GNU ld 2.42 uses SUBALIGN to pack the inputs but also accounts for
their original alignment in the ELF headers. The segment can keep that
alignment even when the shared VMA limits the section's sh_addralign. -/
def inherited (g : Packing.Group) :=
  g.parts.foldr (fun p a => max (p.inputAlignment.getD 1) a) g.align

def reported (legacy : Bool) (r : Region) : Program :=
  let p := program r
  if legacy then {p with align := max p.align (inherited r.run.first)} else p

/-- A shared load must preserve the file, RAM and ROM coordinates
of every byte. Zero-fill and empty sections retain separate loads. -/
def Included (p : Program) (r : Region) :=
  p.segment.vaddr ≤ r.addr ∧ 0 < r.load.filesz ∧ r.load.filesz = r.load.memsz ∧
  r.file = p.segment.offset + (r.addr-p.segment.vaddr) ∧
  r.physical = p.physical + (r.addr-p.segment.vaddr) ∧
  r.addr + r.load.filesz ≤ p.segment.vaddr + p.segment.filesz ∧
  p.flags &&& r.perm = r.perm

instance (p r) : Decidable (Included p r) := by unfold Included; infer_instance

/-- Valid regions have disjoint file and ROM extents. Requiring their
total to equal the full segment size rules out gaps and extra tails. -/
def Joined (legacy : Bool) (p : Program) (xs : List Region) :=
  1 < xs.length ∧ p.segment.kind = 1 ∧
  p.segment.memsz = p.segment.filesz ∧ p.segment.filesz = (xs.map (·.load.filesz)).sum ∧
  p.align = xs.foldr (fun r a => max (reported legacy r).align a) 1 ∧
  p.segment.offset % p.align = p.segment.vaddr % p.align ∧
  (p.flags = 4 ∨ p.flags = 5 ∨ p.flags = 6) ∧
  p.flags = xs.foldr (fun r f => r.perm ||| f) 0 ∧
  ∀ r ∈ xs, Included p r

instance (legacy p xs) : Decidable (Joined legacy p xs) := by unfold Joined; infer_instance

def contributors (rs : List Region) (p : Program) := rs.filter (claims p)

def Describes (legacy : Bool) (rs : List Region) (p : Program) :=
  let xs := contributors rs p
  (xs.length = 1 ∧ ∀ r ∈ xs, Same p (reported legacy r)) ∨ Joined legacy p xs

instance (legacy rs p) : Decidable (Describes legacy rs p) := by unfold Describes; infer_instance

def Published (legacy : Bool) (rs : List Region) (b : ByteArray) :=
  (∀ r ∈ rs, (r.load.filesz ≠ 0 →
      number b 32 8 + 56*number b 56 2 ≤ r.file ∧ r.fileStop ≤ b.size) ∧
    r.file % (reported legacy r).align = r.addr % (reported legacy r).align ∧
    ((loads b).filter fun p => claims p r).length = 1) ∧
  ∀ p ∈ loads b, Describes legacy rs p ∨
    (p.segment = ⟨0x6474e551,0,0,0,0⟩ ∧ p.flags = 6 ∧ p.physical = 0)

instance (legacy rs b) : Decidable (Published legacy rs b) := by unfold Published; infer_instance

/-- A full audit also ties each section name and its header to the
member's own storage. All load checks are independent of this step. -/
def directory (legacy : Bool) (rs : List Region) (b : ByteArray) (machine := 62) : ResultOf Unit := do
  let f ← readInfoFor 8 2 machine b
  let some strings := f.sections[sectionNames b]? | throw "missing overlay names"
  need (strings.kind == 3 && strings.start+strings.size ≤ b.size) "invalid overlay names"
  let off := fun i => number b 40 8 + 64*i
  for o in outputs rs do
    let h := OutputTables.allocatedHeader o.row
    let rows ← f.sections.toList.filterM fun s => do
      return (← nameAt b strings (number b (off s.index) 4)) == o.row.name
    let [s] := rows | throw "missing or repeated overlay section"
    let atRow := off s.index
    let g := o.placed.group
    let align := if legacy then max g.align (Nat.gcd (inherited g) o.placed.addr) else g.align
    need (s.kind == h.kind && s.flags == h.flags && s.start == o.file &&
      s.size == o.placed.stop-o.placed.addr && number b (atRow+16) 8 == o.placed.addr &&
      number b (atRow+48) 8 == align) "invalid overlay section header"

/-- Require one convention across the whole program and section tables. -/
def Headers (legacy : Bool) (rs : List Region) (b : ByteArray) (stripped : Bool) (machine := 62) :=
  Published legacy rs b ∧ (stripped = true ∨ (directory legacy rs b machine).toOption = some ())

instance (legacy rs b stripped machine) : Decidable (Headers legacy rs b stripped machine) := by
  unfold Headers; infer_instance

def Contents (j : Job) (rs : List Region) (b : ByteArray) (stripped : Bool)
    (machine := 62) (flags := 0) :=
  number b 0 8 % 2^56 = 0x00010102464c457f ∧
  number b 16 2 = 2 ∧ number b 18 2 = machine ∧ number b 48 4 = flags ∧ number b 20 4 = 1 ∧ number b 52 2 = 64 ∧
  number b 24 8 = target (placement j rs) j.start ∧
  (Headers false rs b stripped machine ∨ Headers true rs b stripped machine) ∧
  ∀ c ∈ ScriptFill.padding (outputs rs) (slots rs) machine, number b c.pos c.width = c.val

instance (j rs b stripped machine flags) : Decidable (Contents j rs b stripped machine flags) := by unfold Contents; infer_instance

def audit (xs : List Spec) (j : Job) (b : ByteArray) (stripped : Bool)
    (machine := 62) (flags := 0) : ResultOf Unit := do
  need (Stripped.bounded b) "invalid overlay program table"
  let rs ← arrange xs j (some b)
  need (decide (Contents j rs b stripped machine flags)) "invalid overlay load map or directory"
  need (validateAt j.source (placement j rs) b) "invalid overlay payload or relocation"

end LinkReference.Overlay
