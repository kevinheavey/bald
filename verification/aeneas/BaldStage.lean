import OutputApplyTypes
import LinkReferenceEquivalence

/-! The data that passes between the stages of a static x86-64 link by
Bald, and what the reference has in the same place. The elements are the
types of the Rust crates, as Aeneas translates them. Records that Aeneas
cannot translate, such as Resolution and SectionLayout, appear here with
only the fields that later stages read. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open CoreLink (Files)
open Relr.Elf (number)
variable {σ : Type} [Foreign σ]

abbrev Demand := Equivalence.Demand

/-! ## Bald's data -/

/-- The options that decide what a static link contains. -/
structure Settings where
  entry : List Nat
  /-- Names given with -u. -/
  forced : List (List Nat)
  /-- Names and values given with --defsym. -/
  defined : List (List Nat × Nat)
  gc : Bool
  /-- --eh-frame-hdr was given. -/
  index : Bool
  /-- Options that change the inputs or the rest of the file, such as --wrap and --build-id. -/
  finish : LinkFinish.Options
  /-- The words of the command, for options that change only the layout. -/
  words : List String

/-- A file that the command names, with its contents. -/
structure Given where
  path : String
  whole : Bool
  bytes : ByteArray

/-- One object. Bald decodes a relocation table when it needs it, so the
rows that ObjectFile::relas_for returns stand beside the file. -/
structure Parsed (σ : Type) [Foreign σ] where
  file : bald_input_types.ObjectFile (σ := σ)
  rows : Nat → List bald_elf_abi.Rela

/-- What binding decides: Resolution and the COMDAT groups that lost. -/
structure Binding (σ : Type) [Foreign σ] where
  globals : List (bald_resolve_types.Global (σ := σ))
  /-- For each file the global of each symbol, from first_global on. -/
  files : List (List bald_input_types.GlobalId)
  /-- Whether a section of a file belongs to a group that lost. -/
  dropped : Nat → Nat → Bool

/-- FragMap: the entries of one mergeable section and their output section. -/
structure Fragments where
  output : bald_layout_merge_types.OutputSectionId
  /-- Their final offsets count from the start of the output section. -/
  entries : List bald_layout_merge_types.MergeFrag

/-- SectionLayout, before addresses are known. -/
structure Sections where
  outputs : List bald_layout_merge_types.OutputSection
  /-- For each file and section. -/
  placements : Nat → Nat → Option bald_layout_placement.Placement
  merges : List Fragments
  /-- Bytes of an output section that hold merged entries: start and length. -/
  pools : Nat → List (Nat × Nat)
  /-- For each COMMON symbol its output section and offset. -/
  commons : List (bald_input_types.GlobalId × Nat × Nat)
  /-- The output sections with rewritten unwind records and their index. -/
  frames : List Nat
  /-- The output section with the note for a build ID. -/
  note : Option Nat
  /-- Output sections with other notes that Bald writes itself, such as
  merged GNU properties. No input section goes there. -/
  metadata : List Nat

/-- ImageLayout and SymbolLayout. -/
structure Addresses where
  outputs : List bald_layout_merge_types.OutputSection
  segments : List bald_layout_placement.Segment
  /-- ImageLayout::load_align: the alignment that program headers state, or 1 without pages. -/
  page : Nat
  tls : Option bald_layout_placement.Segment
  /-- The extent of .eh_frame_hdr. -/
  index : Option bald_layout_placement.Segment
  /-- The end of the ELF header and program headers in the file. -/
  headers : Nat
  /-- The end of the loaded part of the file. -/
  finish : Nat
  /-- SymbolLayout::values, for each file and symbol. Layouts with lazy
  locals leave some out, and bald_layout_local_value::value supplies them. -/
  values : Nat → Nat → Nat
  entry : Nat

/-! ## Reading an object -/

def bytesOf (s : Aeneas.Std.Slice Aeneas.Std.U8) : ByteArray := ⟨(s.val.map fun x => x.val.toUInt8).toArray⟩

/-- The string of a table that starts at this offset. -/
def text (table : Aeneas.Std.Slice Aeneas.Std.U8) (start : Nat) : List Nat :=
  ((table.val.drop start).map (·.val)).takeWhile (· != 0)

/-- The reference moves reserved indices, such as SHN_ABS, out of the way
of real sections. Files can have more than 0xff00 of these. -/
def index (sym : bald_elf_abi.Sym) (shndx : Nat) : Nat :=
  if 0xff00 ≤ sym.st_shndx.val ∧ sym.st_shndx.val ≠ 0xffff then 0x100000000 + shndx else shndx

structure SameSection (h : bald_elf_abi.Shdr) (s : Relr.Elf.Objects.Section) : Prop where
  kind : h.sh_type.val = s.kind
  flags : h.sh_flags.val = s.flags
  start : h.sh_offset.val = s.start
  size : h.sh_size.val = s.size
  link : h.sh_link.val = s.link
  info : h.sh_info.val = s.info
  stride : h.sh_entsize.val = s.stride

structure SameSymbol (u : bald_input_types.ObjectFile (σ := σ)) (i : Nat) (x : bald_elf_abi.Sym)
    (s : Relr.Elf.Objects.Symbol) : Prop where
  spelling : text u.strtab x.st_name.val = s.name
  /-- Bald turns large COMMON symbols into ordinary ones. -/
  sect : ∃ n k, n.val = i ∧ u.sym_shndx n = .ok k ∧
    index x k.val = if s.sect = LinkIndex.inputLargeCommon then LinkIndex.inputCommon else s.sect
  info : x.st_info.val = s.info
  other : x.st_other.val = s.other
  value : x.st_value.val = s.value
  size : x.st_size.val = s.size

/-- The RELA record at this place in the file. -/
def SameRow (b : ByteArray) (r : bald_elf_abi.Rela) (p : Nat) : Prop :=
  r.r_offset.val = number b p 8 ∧ r.r_info.val = number b (p+8) 8 ∧
    r.r_addend.bv.toNat = number b (p+16) 8

/-- Bald and the reference read the same sections, symbols and names. -/
structure ReadsTables (u : Parsed σ) (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Prop where
  read : Relr.Elf.Objects.readInfoAs 8 1 b = .ok f
  bytes : bytesOf u.file.data = b
  sections : List.Forall₂ SameSection u.file.sections.val f.sections.toList
  /-- Names, if the file has a table of them, and alignments of sections. The
  reference reads them where it needs them.
  Like GNU ld, Bald repairs an alignment that is not a power of two, and the
  reference refuses it. -/
  headers : ∀ i h, u.file.sections.val[i]? = some h →
    (∀ a, a = number b (number b 40 8 + 64*i + 48) 8 → (a = 0 ∨ ∃ k, a = 2^k) → h.sh_addralign.val = a) ∧
    ∀ t, f.sections[Relr.Elf.Objects.sectionNames b]? = some t → t.kind = 3 →
      ∀ n, Relr.Elf.Objects.nameAt b t (number b (number b 40 8 + 64*i) 4) = .ok n →
        text u.file.shstrtab h.sh_name.val = n
  symbols : u.file.symbols.val.length = f.symbols.size ∧
    ∀ i x s, u.file.symbols.val[i]? = some x → f.symbols[i]? = some s → SameSymbol u.file i x s
  /-- Locals come first. Neither parser requires it, but the reference
  checks it before it uses an object. -/
  globals : orderedBindings f = true → ∀ i s, f.symbols[i]? = some s → (s.binding = 0 ↔ i < u.file.first_global.val)

/-- Bald and the reference read the same object. -/
structure Reads (u : Parsed σ) (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Prop extends ReadsTables u b f where
  /-- The rows of loaded sections. The reference first expands CREL tables into
  RELA records at the end of the file. -/
  relocations : ∀ c g, StaticRelocations.expand b f = .ok (c,g) → ∀ s ∈ g.sections.toList,
    s.flags &&& 2 ≠ 0 → s.flags &&& 0x800 = 0 → List.Forall₂ (SameRow c) (u.rows s.index) (rowOffsets g s)

/-- How Bald looks a name up. The keys of the hash are random for each link,
and the route picks one of 16 shards. -/
structure Lookup where
  hash : List Nat → Nat
  route : List Nat → Nat

/-- The parsed form of one section group. The parser takes the hash of a
signature from the table of global names, so an unnamed section symbol among
them would give another one. The reference refuses such an object. -/
structure SameGroup (look : Lookup) (b : ByteArray) (f : Relr.Elf.Objects.FileInfo)
    (g : bald_input_types.ComdatGroup) (s : Relr.Elf.Objects.Section) : Prop where
  comdat : g.comdat = (number b s.start 4 % 2 == 1)
  members : g.members.val.map (fun m => (show Aeneas.Std.U32 from m).val) =
    (List.range (s.size/4 - 1)).map fun j => number b (s.start+4+j*4) 4
  signature : orderedBindings f = true → ∀ sym n, f.symbols[s.info]? = some sym → groupName b f sym = .ok n →
    g.confirm.val = look.hash n ∧ g.sig_len.val = n.length ∧ g.shard.val = look.route n

/-- The tables that the parser prepares for binding. -/
structure Indexed (look : Lookup) (u : Parsed σ) (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Prop where
  shards : ∀ n, look.route n < 16
  /-- Length, shard and hash of each global name. -/
  metas : List.Forall₂ (fun m s => m.len.val = s.name.length ∧ m.c.val = look.hash s.name ∧ m.h.val % 16 = look.route s.name)
    u.file.gsym_meta.val (f.symbols.toList.drop u.file.first_global.val)
  groups : List.Forall₂ (SameGroup look b f) u.file.comdat_groups.val
    (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size))
  /-- Each shard lists its groups in the order of the file. -/
  order : ∀ sh < 16, ∃ start stop, u.file.comdat_offsets.val[sh]? = some start ∧ u.file.comdat_offsets.val[sh+1]? = some stop ∧
    start.val ≤ stop.val ∧ stop.val ≤ u.file.comdat_order.val.length ∧
    ((u.file.comdat_order.val.take stop.val).drop start.val).map (fun g => (show Aeneas.Std.U32 from g).val) =
      (List.range u.file.comdat_groups.val.length).filter fun k =>
        (u.file.comdat_groups.val[k]?).any fun g => g.shard.val == sh

/-! ## The two sets of files -/

/-- What the reference does to an input before it links it. The finishing
stage applies --wrap and --exclude-libs and marks the place of debug
information with local symbols. Then versioned names, packed relocations
and TLS accesses get their plain form. -/
inductive Prepared (o : LinkFinish.Options) (old : ByteArray) : ByteArray → Prop
  | edited {path hide s t new} : (o.object path hide old).run s = .ok (new,t) → Prepared o old (new.getD old)
  | expanded {b f x} : Prepared o old b → Relr.Elf.Objects.readInfoAs 8 1 b = .ok f →
      StaticRelocations.expand b f = .ok x → Prepared o old x.1
  | relaxed {b f x} : Prepared o old b → Relr.Elf.Objects.readInfoAs 8 1 b = .ok f →
      TlsLower.lower b f = .ok x → Prepared o old x.1
  | renamed {b f spelt new} : Prepared o old b → Relr.Elf.Objects.readInfoAs 8 1 b = .ok f →
      StaticVersion.rewrite spelt b f = .ok new → Prepared o old new

/-- The file that the request holds for each object of Bald. -/
structure Match where
  /-- The number that the reference gives to Bald's files. It uses the
  order of the command, and counts unused archive members. -/
  slots : List Nat
  /-- The object with the note for a build ID, which Bald does not need. -/
  note : Option Nat

/-- The number of a section in the reference, also the ID of its part. -/
def Match.section (m : Match) (file sec : Nat) : Nat := sec + LinkIndex.stride * m.slots.getD file 0

/-- All files of a request. Those of the last archives may stay unused. -/
def Contents (d : Demand) (files : List ByteArray) : Prop :=
  ∃ ms, archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms ∧
    files = d.request.regular ++ ms

/-- Bald and the reference link the same objects. -/
structure SameFiles (x : Settings) (d : Demand) (raw : List ByteArray) (m : Match)
    (i : LinkResolve.Input) : Prop where
  length : m.slots.length = raw.length
  distinct : (m.slots ++ m.note.toList).Nodup
  same : ∀ files : List ByteArray, Contents d files → ∀ (k : Nat) b n, raw[k]? = some b → m.slots[k]? = some n →
    ∃ new, files[n]? = some new ∧ Prepared x.finish b new
  selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ↔
    n ∈ m.slots ∨ m.note = some n
  /-- The files that the command names itself keep their order. -/
  ordered : (m.slots.filter (d.named.contains ·)).Pairwise (· < ·)
  note : m.note.isSome = x.finish.buildId.isSome
  /-- The object with the note holds nothing else, and the ID is still zero. -/
  identity : ∀ files : List ByteArray, Contents d files → ∀ n, m.note = some n → ∃ b id, files[n]? = some b ∧
    x.finish.buildId = some id ∧ LinkFinish.noteReads b id.size = true

/-- The object that the reference selects for a file of Bald. -/
def Match.object (m : Match) (i : LinkResolve.Input) (file : Nat) : Option LinkResolve.Object :=
  m.slots[file]?.bind fun n => (LinkResolve.select i).find? fun o => o.fileSlot == some n

/-- A file that takes part in the choice between groups. -/
def Grouped (m : Match) (i : LinkResolve.Input) (a : Nat) : Prop :=
  ∃ x, m.object i a = some x ∧ (x.groups ≠ [] ∨ x.linkonce.entries ≠ [])

/-- Both files have a weak definition of one name, or both have groups. -/
def Rival (m : Match) (i : LinkResolve.Input) (a b : Nat) : Prop :=
  (Grouped m i a ∧ Grouped m i b) ∨
    ∃ x y, m.object i a = some x ∧ m.object i b = some y ∧ ∃ d ∈ x.defs, ∃ e ∈ y.defs, d.key = e.key ∧
      d.weak = true ∧ e.weak = true

/-- The place of a file of Bald among the objects that the reference selects. -/
def Match.turn (m : Match) (i : LinkResolve.Input) (file : Nat) : Nat :=
  ((LinkResolve.select i).map LinkResolve.Object.fileSlot).idxOf (m.slots[file]?)

/-- Bald puts its files in the order of the command, and the first copy
of a weak definition or COMDAT group wins. An archive member can load
earlier than that order says. Then its origin holds a rank. Bald leaves
the ranks out if they cannot change a winner. -/
structure InOrder (m : Match) (i : LinkResolve.Input) (origins : List bald_input_origin.Origin) : Prop where
  length : origins.length = m.slots.length
  /-- Two files that compete for a name or a group. -/
  pairs : ∀ a b x y, a < b → origins[a]? = some x → origins[b]? = some y → Rival m i a b →
    ∃ late, bald_input_origin.Origin.loaded_before y x = .ok late ∧ (late = true ↔ m.turn i b < m.turn i a)
  /-- Ranks on extracted members alone say nothing about a file that the
  command names, so no such file with groups can follow a member with groups. -/
  eager : (∀ x ∈ origins, ∀ n, bald_input_origin.Origin.impl.extraction_order x = .ok n → n.val = 0 →
      ∀ k, bald_input_origin.Origin.load_order x = .ok k → k.val = 0) →
    ∀ a b x y n k, a < b → Grouped m i a → Grouped m i b → origins[a]? = some x → origins[b]? = some y →
      bald_input_origin.Origin.impl.extraction_order x = .ok n → bald_input_origin.Origin.impl.extraction_order y = .ok k →
      n.val ≠ 0 → k.val ≠ 0

/-- One symbol in both numberings. A marked file has one more local
symbol at the front. -/
structure SameUse (d : Demand) (raw : List ByteArray) (m : Match) (file sym : Nat)
    (s : Relr.Elf.Objects.Symbol) : Prop where
  intro : ∃ (files : List ByteArray) (old new : ByteArray) (f g : Relr.Elf.Objects.FileInfo) (n : Nat), Contents d files ∧ raw[file]? = some old ∧ m.slots[file]? = some n ∧
    files[n]? = some new ∧ Relr.Elf.Objects.readInfoAs 8 1 old = .ok f ∧
    Relr.Elf.Objects.readInfoAs 8 1 new = .ok g ∧
    g.symbols[if g.symbols.size = f.symbols.size then sym else sym + 1]? = some s

end BaldStage
