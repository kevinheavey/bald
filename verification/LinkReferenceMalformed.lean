import LinkReferenceCommand
import LinkFinishDebug

/-! Objects that the reference links and Bald refuses. Most contradict the ELF
specification in a table that the reference does not need, or needs only in
part. GNU ld and LLD refuse many of them too. -/
namespace LinkReference.Equivalence
open LinkObjects Relr.Elf Relr.Elf.Objects

/-- A table of names starts and ends with a zero byte. -/
def Enclosed (b : ByteArray) (s : Section) : Prop :=
  s.size ≠ 0 ∧ bytes b s.start = 0 ∧ bytes b (s.start+s.size-1) = 0

/-- The field at this offset of a section header. -/
def headerField (b : ByteArray) (s : Section) (offset n : Nat) : Nat := number b (number b 40 8 + 64*s.index + offset) n

/-- A section with its contents, which NOBITS and the null section lack. -/
def filled (b : ByteArray) (s : Section) (name : ByteArray) : LinkEdit.Section where
  name := name
  kind := s.kind
  flags := s.flags
  align := headerField b s 48 8
  stride := s.stride
  size := s.size
  data := if s.kind == 8 || s.kind == 0 then .empty else b.extract s.start (s.start+s.size)

/-- The name of a section, from the table of names up to its end. -/
def label (b : ByteArray) (f : FileInfo) (s : Section) : ByteArray :=
  if sectionNames b = 0 then .empty else match f.sections[sectionNames b]? with
    | some t => b.extract (t.start + headerField b s 0 4) (t.start+t.size)
    | none => .empty

/-- The section is compressed, by its flag or its old name. -/
def packed (s : LinkEdit.Section) : Bool :=
  s.flags &&& 0x800 != 0 || (LinkFinish.hasPrefix s.name ".zdebug_" && LinkFinish.hasPrefix s.data "ZLIB")

/-- The section has contents that Bald can restore. -/
def Restored (s : LinkEdit.Section) : Prop :=
  (s.flags &&& 0x800 ≠ 0 ∨ 12 ≤ s.data.size) ∧
    ∃ t, LinkFinish.expand s = .ok t ∧ t.size ≤ 2^32 ∧ ∃ n < 32, t.align = 2^n

/-- A relocation table cannot apply to the null section or to a table of relocations, symbols, strings or section indices. -/
def unwritten (s : Section) : Bool := s.relocations || [0,2,3,18].contains s.kind

/-- A reason for Bald to refuse an object of which the reference reads this much. -/
inductive Malformed (b : ByteArray) (f : FileInfo) : Prop
  /-- Bald numbers the entries of its tables with 32 bits. -/
  | huge : 2^32 - 1 ≤ b.size → Malformed b f
  /-- Bald marks images that it converted in two padding bytes of the identification. -/
  | marked : bytes b 14 = 2 ∨ bytes b 15 = 1 → Malformed b f
  | sectionNames {s} : sectionNames b ≠ 0 → f.sections[sectionNames b]? = some s → s.kind ≠ 3 ∨ ¬Enclosed b s → Malformed b f
  | unnamed {s names} : s ∈ f.sections → sectionNames b ≠ 0 → f.sections[sectionNames b]? = some names →
      names.size ≤ headerField b s 0 4 → Malformed b f
  /-- A name in a file without a table of them. -/
  | nameless {s} : s ∈ f.sections → sectionNames b = 0 → headerField b s 0 4 ≠ 0 → Malformed b f
  /-- Bald rounds an alignment down to its lowest bit, which has to be below 4 GiB. -/
  | alignment {s} : s ∈ f.sections → headerField b s 48 8 ≠ 0 → headerField b s 48 8 % 2^32 = 0 → Malformed b f
  | symbolNames {t s} : f.table ≠ 0 → f.sections[f.table]? = some t → f.sections[t.link]? = some s →
      s.size ≠ 0 → ¬Enclosed b s → Malformed b f
  /-- sh_info does not separate the local symbols from the others. -/
  | mixed : f.table ≠ 0 → orderedBindings f = false → Malformed b f
  | localCommon {i s} : f.symbols[i]? = some s → i ≠ 0 → s.binding = 0 → LinkIndex.isCommon s.sect = true → Malformed b f
  /-- An object of GCC that holds only its intermediate code. -/
  | slim {s t} : s ∈ f.symbols → s.name = LinkReserved.ascii "__gnu_lto_slim" →
      t ∈ f.sections → LinkFinish.hasPrefix (label b f t) ".gnu.lto_" = true → Malformed b f
  /-- A relocation table for no section, or for a table that a linker writes itself. -/
  | target {r} : r ∈ f.sections → r.relocations = true →
      r.info = 0 ∨ f.sections[r.info]?.all unwritten = true → Malformed b f
  | shared {r s} : r ∈ f.sections → s ∈ f.sections → r.index ≠ s.index → r.relocations = true → s.relocations = true →
      r.info = s.info → Malformed b f
  | unlinked {r} : r ∈ f.sections → r.relocations = true → r.link ≠ f.table → Malformed b f
  /-- The x86-64 ABI has only relocations with addends. LLD and the reference take the others too. -/
  | implicit {r} : r ∈ f.sections → r.kind = 9 → Malformed b f
  | stride {r} : r ∈ f.sections → r.kind = 4 → r.stride ≠ 24 ∨ r.size % 24 ≠ 0 → Malformed b f
  | compact {r} : r ∈ f.sections → r.kind = crelKind → (∀ rs, StaticRelocations.records b f r ≠ .ok rs) → Malformed b f
  /-- A relocation of a loaded section that uses a missing symbol or lies behind the section. -/
  | outside {r s rs x} : r ∈ f.sections → f.sections[r.info]? = some s → s.flags &&& 2 ≠ 0 →
      (r.kind = 4 ∧ rs = (List.range (r.size/24)).map (fun i => StaticRelocations.row b (r.start+24*i)) ∨
        StaticRelocations.records b f r = .ok rs) →
      x ∈ rs → f.symbols.size ≤ x.symbol ∨ s.size < x.offset → Malformed b f
  /-- A field with its addend that lies behind the contents of a compressed section. The reference
  looks for the addend in the compressed bytes. -/
  | behind {r s t rs x n} : r ∈ f.sections → r.kind = crelKind → f.sections[r.info]? = some s → s.flags &&& 0x800 ≠ 0 →
      LinkFinish.expand (filled b s (label b f s)) = .ok t → StaticRelocations.decodeTable b r = .ok rs → rs.hasAddends = false →
      x ∈ rs.rows → StaticRelocations.width x.code = .ok n → t.size < x.offset + n → Malformed b f
  | signature {g} : g ∈ f.sections → g.kind = 17 → 4 ≤ g.size → f.symbols.size ≤ g.info → Malformed b f
  | member {g j} : g ∈ f.sections → g.kind = 17 → 4*j + 8 ≤ g.size →
      number b (g.start+4+4*j) 4 = 0 ∨ f.sections.size ≤ number b (g.start+4+4*j) 4 → Malformed b f
  /-- The reference cannot restore these contents either, but does not need
  them if it leaves debug information out. That includes zstd, which it does not know. -/
  | contents {s} : s ∈ f.sections → packed (filled b s (label b f s)) = true → ¬Restored (filled b s (label b f s)) → Malformed b f

/-- Nothing is claimed about an object that the reference can read only
after it changed the object itself, for example for --wrap. -/
def Unfit (b : ByteArray) : Prop := ∀ f, readInfoAs 8 1 b = .ok f → Malformed b f

end LinkReference.Equivalence
