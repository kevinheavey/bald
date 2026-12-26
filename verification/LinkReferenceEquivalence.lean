import LinkReferenceCommand
import LinkReferenceNamed
import LinkReferenceFramePool
import LinkReferenceSpared
import LinkReferenceMalformed

/-! The older end-to-end claim, about freestanding static x86-64 links: Bald and the
freestanding stages of the reference produce the same program from the same command and files.
LinkReferenceSystemEquivalence has the claim for all links. This one stays as an intermediate form of the finished proofs.
Equivalent states it for any linker, viewed as a function. The command has
the meaning that GNU ld gives it, so Bald runs as `ld` or with a leading
`--flavor ld.bfd`. Its LLD mode searches archives by another rule. The
claim is proved here for these stages themselves, which shows that it can be
met. Proving it for Bald is stream 10 of the roadmap. -/
namespace LinkReference.Equivalence
open CoreLink (Disk Files Snapshot)
open LinkObjects Command

/-- One link as a build system sees it. A refusal carries no output. -/
abbrev Linker := Files → List String → Option ByteArray

/-- The Lean linker. -/
def reference : Linker := fun files args =>
  ((Command.link args : Snapshot ByteArray).run files).toOption

/-- The Lean linker with its freestanding stages, which the claim in this file is about. -/
def freestanding : Linker := fun files args =>
  ((Command.linkFreestanding args : Snapshot ByteArray).run files).toOption

/-- The selected inputs that an image has to contain, placed at `l`. Section
contents, relocations and symbol winners come from the input files. Names such
as _end stand for addresses in the image itself, so each image supplies its
own values. -/
inductive Source (r : Request) (b : ByteArray) (l : LinkPlan.Layout) : LinkObjects.Job → Prop
  | mapped {p} : Boundaries.resolve r (some (loads b)) = .ok p → Source r b l p.job
  | bounded {p stripped} : SectionBounds.provide r (.audit b stripped) = .ok (some p) → Source r b l p.job
  /-- Every value serves the purpose of its name, without following the
  exact rule of the reference. -/
  | named {c j} : Named.Resolves r c j → Named.Placed c j l (loads b) → Source r b l j
  /-- The image can hold the unwind records in another form. They have no
  place in the layout then, so no live field can refer to them. -/
  | unframed {j} : Source r b l j → (∀ p ∈ j.parts, p.block.unwind = true → ∀ x ∈ l, x.id ≠ p.block.id) →
      Source r b l (Named.unframed j)
  /-- The linker can store zero-filled sections in the file. -/
  | stored {j} (ids : List Nat) : Source r b l j → Source r b l (Named.store j ids)
  /-- Entries of mergeable sections can be placed one by one. The linker
  chooses the sections that it divides. -/
  | divided {j es} : Source r b l j → Entities.Divides j es → Source r b l (Entities.lower j es)

/-- The image is the program that the request describes, at some
placement. Through its program headers a loader sees every live section
with each relocation resolved to the prescribed definition, zeros in
BSS, suitable permissions and the requested entry point. Equal bytes may
share storage only in mergeable sections. Constructors and startup code of
the `named` inputs keep their order. -/
def Realizes (r : Request) (named : List Nat) (b : ByteArray) : Prop :=
  Entities.link r = .ok b ∨ ∃ j l, Source r b l j ∧ Named.Holds j l b ∧
    Order.Kept named j l b

/-- With thread-local storage or a compacted unwind index, the image
must also supply the initial TLS block. If the command asks for the index,
it has one correct entry for each live function. -/
def RealizesRuntime (r : Request) (named : List Nat) (index : Bool) (b : ByteArray) : Prop :=
  Runtime.link r = .ok b ∨
    ∃ x, Frames.Audit.prepare r = .ok x ∧ Nonempty (Frames.Audit.Pooled x b index named)

/-- GNU ld for x86-64 refuses these, so no link that works with it has them, and the claims are about GNU mode.
Bald and the reference take them for other linkers, most of them for LLVM's LTO. They are never proved or counted as such.
[A test](system_link_options.py) (`strangers`) fails if GNU ld takes one. -/
def refusedByGnu : List String :=
  ["static-pie","no-pic-executable","no-fix-cortex-a53-843419","check-dynamic-relocations",
   "no-check-dynamic-relocations","no-apply-dynamic-relocs","no-fork","perf",
   "disable-verify","plugin-save-temps","opt-remarks-with-hotness","lto-O2","lto-CGO2","lto-debug-pass-manager",
   "lto-pgo-warn-mismatch","no-lto-pgo-warn-mismatch","lto-whole-program-visibility","no-lto-whole-program-visibility",
   "no-lto-validate-all-vtables-have-type-infos","lto-unique-basic-block-section-names",
   "no-lto-unique-basic-block-section-names","lto-basic-block-address-map","no-lto-basic-block-address-map",
   "lto-cs-profile-generate"]

/-- The reference takes these options too, but Bald does not, or it checks
the values that the reference ignores. Equivalence says nothing about them. -/
def unshared : List String :=
  (inertValue.filter (!["plugin","plugin-opt"].contains ·) ++
   ["no-pie-warning","no-stats","detect-odr-violations","V",
    "enable-non-contiguous-regions-warnings","full-shutdown","call-graph-profile-sort",
    "bp-compression-sort-startup-functions","no-lto-","lto-validate-all-vtables-have-type-infos",
    "threads","color-diagnostics","save-temps",
    "optimize-layout","extend-branches","relax-gp","no-relax-gp","relax-fast","fix-cortex-a53-843419",
    "flavor","archive-mode","fortran-common","no-fortran-common","repair",
    "package-metadata","Ttext","Tdata","Tbss","section-start","script","sort-section","nmagic","omagic",
    "d","dc","dp","Ur",
    "unique","force-group-allocation","copy-dt-needed-entries","add-needed",
    "retain-symbols-file","default-symver","version-exports-section","undefined-glob",
    "noinhibit-exec","noinhibit_exec","print-archive-stats","why-extract"] ++ refusedByGnu).map ("--" ++ ·) ++
  -- Read-only data is then executable too, which the reference doesn't do yet.
  ["-z noseparate-code"] ++
  inertKeywordValues.map ("-z " ++ ·)

/-- GCC passes options for its own LTO plugin. They start with a dash or name a file, and no linker looks at them without
such an object. Bald checks the ones that LLVM's plugin has, such as `jobs=2`, and the reference does not. -/
def plugins (words : List String) : Prop := ∀ w ∈ words, w.startsWith "-plugin-opt" ∨ w.startsWith "--plugin-opt" →
  w.startsWith "-plugin-opt=-" ∨ w.startsWith "-plugin-opt=/"

/-- Only GNU ld defines __etext. -/
def etext : Nat := key (LinkReserved.ascii "__etext")

/-- GNU ld's default script assigns these names even if an input or --defsym
defines them, and so does Bald in GNU mode. The reference should too, but it
keeps the definition as LLD does. -/
def Assigned (n : List Nat) : Prop := n ∈ ["_edata","__bss_start","_end"].map LinkReserved.ascii

/-- No selected input defines a name that the default script assigns. -/
def Unassigned (i : LinkResolve.Input) : Prop :=
  ∀ o ∈ LinkResolve.select i, ∀ t ∈ o.defs, ∀ n, Assigned n → t.key ≠ key n

/-- The program can contain this definition: its section is a part of the program and no follower (SHF_LINK_ORDER) of another one,
or it has none, as an absolute symbol and a COMMON one. -/
def Stays (i : LinkResolve.Input) (ps : List Part) (e : LinkResolve.Defn) : Prop :=
  e.sectionId ∉ LinkResolve.discarded i ∧ (∀ p ∈ ps, p.block.id = e.sectionId → p.block.linkOrder = none) ∧
    (e.sectionId = 0 ∨ 2^32 ≤ e.sectionId % LinkIndex.stride ∨ ∃ p ∈ ps, p.block.id = e.sectionId)

instance (i ps e) : Decidable (Stays i ps e) := by unfold Stays; infer_instance

/-- For each name that a selected archive member defines, some file has a definition that the program can contain. Otherwise a linker can
define the name itself. GNU ld and Bald have loaded the member by then, and the reference would not load it for a name that it has already.
This is wider than necessary: only names that a linker can define itself matter. So it also leaves out a link in which a member's losing
copy of a COMDAT group has an extra weak `helper` that the winner lacks, though no linker makes a `helper`. -/
def Lasting (i : LinkResolve.Input) (ps : List Part) : Prop :=
  ∀ o ∈ LinkResolve.select i, o ∈ i.archive → ∀ t ∈ o.defs, ∃ a ∈ LinkResolve.select i, a.fileSlot ≠ none ∧ ∃ e ∈ a.defs, e.key = t.key ∧ Stays i ps e

/-- An allocated input section. -/
structure Contribution where
  header : Relr.Elf.Objects.Section
  name : List Nat
  align : Nat

def Contribution.output (x : Contribution) : List Nat := Named.outputName x.name
/-- The flags that the output section gets from it. -/
def Contribution.access (x : Contribution) : Nat := (x.header.flags ||| Named.usual x.name) &&& 5

/-- It belongs to a selected file. -/
def Contributes (files : List ByteArray) (i : LinkResolve.Input) (x : Contribution) : Prop :=
  ∃ k b f t, some k ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ∧ files[k]? = some b ∧
    Relr.Elf.Objects.readInfoAs 8 1 b = .ok f ∧ x.header ∈ f.sections ∧ x.header.flags &&& 2 ≠ 0 ∧
    f.sections[Relr.Elf.Objects.sectionNames b]? = some t ∧
    let row := Relr.Elf.number b 40 8 + 64*x.header.index
    Relr.Elf.Objects.nameAt b t (Relr.Elf.number b row 4) = .ok x.name ∧ x.align = Relr.Elf.number b (row+48) 8

/-- A table for stack traces, or one with unwind records under another name than `.eh_frame`. -/
def Traced (n : List Nat) : Prop := n = LinkReserved.ascii ".sframe" ∨ (LinkReserved.ascii ".eh_frame.").isPrefixOf n = true

/-- Input sections that share an output section agree with each other.
Linkers mix others in ways that the reference does not. -/
structure Separate (gc : Bool) (files : List ByteArray) (i : LinkResolve.Input) : Prop where
  /-- Otherwise one segment is writable and executable. -/
  access : ∀ x y, Contributes files i x → Contributes files i y → x.output = y.output →
    x.access &&& 1 ≠ 0 → y.access &&& 4 = 0
  /-- Bald refuses to mix thread-local and other data. -/
  threads : ∀ x y, Contributes files i x → Contributes files i y → x.output = y.output →
    x.header.flags &&& 0x400 = y.header.flags &&& 0x400
  /-- COMMON symbols go there. -/
  commons : ∀ x, Contributes files i x → x.output ∈ [".bss",".lbss"].map LinkReserved.ascii → x.header.flags &&& 0x400 = 0
  /-- The flags of an empty section count, but it is no part of the program. The same can happen with
  --gc-sections if GNU ld keeps a section that the reference drops. -/
  spare : ∀ x y, Contributes files i x → Contributes files i y → x.output = y.output →
    (x.header.size = 0 ∨ gc = true) → y.header.size ≠ 0 → x.access &&& y.access = x.access
  /-- Anything else in .init would lie between the pieces of the routine. -/
  routines : ∀ x, Contributes files i x → x.name ∈ [".init",".fini"].map LinkReserved.ascii → x.header.size ≠ 0 →
    startup x.name x.header.flags = true ∧ x.header.kind ≠ 8
  /-- Bald writes one table from all of them. The reference copies them. -/
  traces : ∀ x, Contributes files i x → ¬Traced x.name
  /-- The reference aligns constructors to 8 bytes even if their section asks for less. -/
  arrays : ∀ x, Contributes files i x → (LinkArrays.family x.name).isSome → x.header.size ≠ 0 → x.align = 8

/-- No code or data refers to an unwind record. Linkers rewrite the records,
so such an address has no fixed meaning. -/
def Unread (i : LinkResolve.Input) (ps : List Part) : Prop :=
  ∀ p ∈ ps, p.block.unwind = false → ∀ a ∈ p.block.sites, ∀ t, a.key.bind (LinkPlan.oracle i) = some t →
    ∀ q ∈ ps, q.block.unwind = true → t.sectionId ≠ q.block.id

/-- No name such as __start_x stands for the bounds of a mergeable section.
GNU ld and Bald store equal entries once, so such a range has fewer entries
than the inputs. The reference keeps them all. -/
def Unpooled (opt : LinkOptions) (i : LinkResolve.Input) (ps : List Part) : Prop :=
  ∀ e ∈ SectionBounds.requests opt i ps, ∀ p ∈ ps, p.block.id ∈ e.ids → p.flags &&& 16 = 0

/-- No group contains another. Bald joins the inner group to the outer one, also
if it comes from a library script. That can select another member than GNU ld and
the reference do. -/
def Flat (xs : List ScriptSource.Argument) : Prop :=
  ∀ ys, .group ys ∈ xs → ∀ zs, .group zs ∉ ys

/-- A file with contents `b` is this object, or an archive with this
member. The paths of a thin archive can have any contents here. -/
inductive Stored (mode : ReadMode) (b : ByteArray) : ByteArray → Prop
  | file : Stored mode b b
  | member {a : Archive} {base ms m} : (a = .regular b ∨ a = .bsd b ∨ ∃ fs, a = .thin b fs) →
      a.lazyMembers base mode = .ok ms → m ∈ ms → Stored mode b m

/-- A selected file needs a name that no selected file defines, but some
file of the command does. GNU ld and the reference search an archive once,
so they do not go back to it. In GNU mode Bald does, which links circular
libraries without `--start-group`. That can add members and definitions. -/
def Passed (files : Files) (xs : List ScriptSource.Argument) (opt : LinkOptions) (mode : ReadMode) (i : LinkResolve.Input) : Prop :=
  ∃ o ∈ LinkResolve.select i, ∃ r ∈ o.refs, r.weak = false ∧
    (∀ x ∈ LinkResolve.select i, LinkResolve.provides r.key x = false) ∧
    ∃ f ∈ ScriptSource.filesOf xs, ∃ b m j ps a, files.read f.1 = some b ∧ Stored mode b m ∧
      decodeWith [] [m] opt mode = .ok (j,ps,a) ∧ ∃ x ∈ j.archive, LinkResolve.provides r.key x = true

/-- The selected files have a weak, a tentative (COMMON) and a strong definition
of one name. GNU ld skips a strong one that it passes while the weak one is
in force, also if a tentative one comes later. So does Bald if it
takes the references in scan order. The reference can load it then. -/
def Overtaken (i : LinkResolve.Input) : Prop :=
  ∃ a ∈ LinkResolve.select i, ∃ x ∈ a.defs, ∃ b ∈ LinkResolve.select i, ∃ y ∈ b.defs, ∃ c ∈ LinkResolve.select i, ∃ z ∈ c.defs,
    x.key = z.key ∧ y.key = z.key ∧ x.weak = true ∧ y.common.isSome = true ∧ z.weak = false ∧ z.common = none

/-- What one command asks for. -/
structure Demand where
  mode : LinkDelta.Frontend.Mode
  request : Request
  /-- --eh-frame-hdr was given. -/
  index : Bool
  /-- The positions of the inputs which the command names itself. Archives
  supply the others. -/
  named : List Nat

def Demand.reading (d : Demand) : ReadMode :=
  match d.mode with
  | .ordinary => .reference
  | .runtime => .runtime

/-- The files that a link reads, with the archive members `ms`, have only what linkers treat alike. -/
def Comparable (files : Files) (inputs : List ScriptSource.Argument) (r : Request) (mode : ReadMode) (ms : List ByteArray) (i : LinkResolve.Input)
    (ps : List Part) : Prop :=
  (∀ o ∈ LinkResolve.select i, ∀ x ∈ o.refs, x.key ≠ etext) ∧ Separate r.gc (r.regular ++ ms) i ∧ Unread i ps ∧
    Unpooled r.options i ps ∧ ¬Passed files inputs r.options mode i ∧ ¬Overtaken i ∧ Unassigned i ∧ Lasting i ps

/-- What the command asks for, when it is a static x86-64 link with the
default layout and options that both linkers know. The planning stages of
the reference define this, so options, archive searches and COMDAT choices
are part of the claim. Its inputs can have extra local symbols, which mark
the place of debug information, and one more object with the note for a
build ID. The last condition is about what the reference reads: the files of the
request, and the members of the archives that are left in it. With --icf each linker chooses which functions share their code,
so the claim leaves it out. -/
inductive Asks (files : Files) (args : List String) : Demand → Prop
  | intro {words s src script p r mode} : (CoreLink.Command.expand .gnu 16 args : Snapshot _).run files = .ok words →
      plugins words → (interpret args : Snapshot State).run files = .ok s →
      (∀ o ∈ s.job.given, o ∉ unshared) → s.job.finish.icf = none →
      (s.job.read : Snapshot _).run files = .ok (src,script) → Flat src.files →
      (s.job.freestanding : Snapshot Planned).run files = .ok p →
      p.image = .static (.image (.regular r mode)) → r.options.script = none →
      -- Only a script gives such names a value before the reference defines its own.
      r.options.markers = [] →
      (∀ ms i ps a, archiveGroup r.regular.length r.archives (Demand.reading ⟨mode,r,s.job.frameHeader,p.notes.named⟩) = .ok ms →
        decodeWith r.regular ms r.options (Demand.reading ⟨mode,r,s.job.frameHeader,p.notes.named⟩) = .ok (i,ps,a) →
        Comparable files src.files r (Demand.reading ⟨mode,r,s.job.frameHeader,p.notes.named⟩) ms i ps) →
      Asks files args ⟨mode,r,s.job.frameHeader,p.notes.named⟩

/-- The last stage can move the section headers, add symbols and debug
information behind the program, and fill in a build ID. A loader sees no
difference except for that ID. -/
def Meets (d : Demand) (b : ByteArray) : Prop :=
  ∃ own, LinkFinish.Extends own b ∧ match d.mode with
    | .ordinary => Realizes d.request d.named own
    | .runtime => RealizesRuntime d.request d.named d.index own

/-- The files that the link reads and selects. -/
def Demand.selected (d : Demand) : List ByteArray :=
  match archiveGroup d.request.regular.length d.request.archives d.reading with
  | .error _ => []
  | .ok ms => match decodeWith d.request.regular ms d.request.options d.reading with
    | .error _ => []
    | .ok (i,_,_) => (LinkResolve.select i).filterMap fun o => o.fileSlot.bind ((d.request.regular ++ ms)[·]?)

/-- What the sections of a file can take in memory, with the padding for their alignment. -/
def carried (b : ByteArray) : Nat :=
  match Relr.Elf.Objects.readInfoAs 8 1 b with
  | .error _ => 0
  | .ok f => ((f.sections.toList.filter (·.flags &&& 2 != 0)).map fun s =>
      s.size + 2 * max 1 (Relr.Elf.number b (Relr.Elf.number b 40 8 + 64 * s.index + 48) 8)).sum

/-- More than any linker needs for these parts, with padding, headers and tables. A thread-local block can need the largest
alignment three times: before `.tbss`, inside it and after its end. GNU ld and Bald also keep sections that the reference drops:
empty ones, whose alignment still counts, and those that GNU ld's script has under KEEP. So the inputs count as a whole too. -/
def room (d : Demand) (j : LinkObjects.Job) : Nat :=
  2^20 + 2 * (d.selected.map carried).sum + 2 * (j.parts.map fun p => p.size + 2 * max 1 p.alignment).sum

/-- Everything lies in one window near the usual start of an executable. -/
def Compact (d : Demand) (j : LinkObjects.Job) (l : LinkPlan.Layout) (ps : List Program) (block : Tls.Audit.Template) : Prop :=
  ∃ base ≤ 2^22,
    (∀ p ∈ j.parts, base ≤ (LinkPlan.atId l p.block.id).address ∧
      (LinkPlan.atId l p.block.id).address + p.size ≤ base + room d j) ∧
    (∀ h ∈ ps, h.segment.kind = 1 → base ≤ h.segment.vaddr ∧
      h.segment.vaddr + h.segment.memsz ≤ base + room d j) ∧
    ∀ h ∈ block, base ≤ h.vaddr ∧ Relr.Dynamic.TlsLayout.Mir.threadPointer h ≤ base + room d j

/-- The selected program with all addresses known. -/
inductive Places (d : Demand) (l : LinkPlan.Layout) (ps : List Program) :
    Tls.Audit.Template → LinkObjects.Job → Prop
  | ordinary {c i j ids es} : d.mode = .ordinary → Named.Resolves d.request c i → Named.Placed c i l ps →
      (j = i ∨ j = Named.unframed i) → (es = [] ∨ Entities.Divides (Named.store j ids) es) →
      Places d l ps none (Frames.Audit.cut (Named.store j ids) es)
  | runtime {x block ids es} : d.mode = .runtime → Frames.Audit.prepare d.request = .ok x →
      (es = [] ∨ Entities.Divides (Named.store x.job ids) es) →
      Places d l ps block (Tls.Audit.withParts (Frames.Audit.cut (Named.store x.job ids) es)
        ((Frames.Audit.cut (Named.store x.job ids) es).parts ++ Frames.Audit.moved x ids es) block)

/-- An input has unwind records. The reference leaves them out if the command asks for no index, but other linkers keep them. -/
def Unwinds (d : Demand) : Prop :=
  ∃ ms i ps a, archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms ∧
    decodeWith d.request.regular ms d.request.options d.reading = .ok (i,ps,a) ∧ ∃ p ∈ ps, p.block.unwind = true

/-- Unwind records and their index hold distances of 32 bits with a sign. They reach everything in a smaller program than this.
This only allows Bald to refuse the link, never a different output. -/
def Wide (d : Demand) (j : LinkObjects.Job) : Prop := (d.index = true ∨ Unwinds d) ∧ 2^31 ≤ room d j

/-- Some compact placement puts a target out of reach of its field, for
example a 16-bit distance between two sections, or can do so for unwind records. Linkers order sections
differently, so one can succeed where another has to refuse. -/
def Crowded (d : Demand) : Prop :=
  ∃ l ps block j, Places d l ps block j ∧ Compact d j l ps block ∧ LinkPlan.covered j.source l = true ∧
    -- Zero-filled thread-local data has no memory of its own.
    (j.parts.filter fun p => !isTls p.flags).Pairwise (fun p q => Apart l p q ∨ Sharing.shared l p q = true) ∧
    ((∃ f ∈ LinkPlan.plan j.source l (LinkPlan.oracle j.source.input),
      f.kind.form.admit f.expression = false) ∨ Wide d j)

/-- The room that a part can take next to merged entries. Each entry can
need padding of its own. -/
def spread (p : Part) : Nat :=
  if p.flags &&& 16 = 0 then p.size + max 1 p.alignment else 2 * p.size * max 1 p.alignment

/-- Mergeable sections that Bald or LLD refuse and the reference keeps in
one piece: writable ones, strings without a terminator, and uses of a byte
outside the section. Offsets of merged entries have 32 bits in Bald, so it
also refuses them next to gigabytes of other data. -/
def Unmergeable (d : Demand) : Prop :=
  ∃ ms i ps a, archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms ∧
    decodeWith d.request.regular ms d.request.options d.reading = .ok (i,ps,a) ∧
    ∃ p ∈ ps, p.flags &&& 16 ≠ 0 ∧
      (p.flags &&& 1 ≠ 0 ∨ (p.flags &&& 32 ≠ 0 ∧ Sharing.terminated p = false) ∨
        (∃ q ∈ ps, ∃ x ∈ q.block.sites, ∃ t, x.key.bind (LinkPlan.oracle i) = some t ∧
          t.sectionId = p.block.id ∧ (Entities.offset x t).all (· ≤ p.size) = false) ∨
        2^31 ≤ ((ps.filter (!·.zeroFill)).map spread).sum)

/-- What the reference does to an input before it links it, each step at most once and in this order. The finishing stage applies --wrap
and --exclude-libs and marks the place of debug information with local symbols. If a selected file needs it, packed relocations then get
their plain form and TLS accesses their shortest one, and at last versioned names get their plain spelling (`StaticInputs.project`). -/
inductive Prepared (o : LinkFinish.Options) (old : ByteArray) : ByteArray → Prop
  | edited {path hide s t new} : (o.object path hide old).run s = .ok (new,t) → Prepared o old (new.getD old)
  | relaxed {path hide s t new f x y} : (o.object path hide old).run s = .ok (new,t) → Relr.Elf.Objects.readInfoAs 8 1 (new.getD old) = .ok f →
      StaticRelocations.expand (new.getD old) f = .ok x → TlsLower.lower x.1 x.2 = .ok y → Prepared o old y.1
  | renamed {path hide s t new f x y spelt last} : (o.object path hide old).run s = .ok (new,t) → Relr.Elf.Objects.readInfoAs 8 1 (new.getD old) = .ok f →
      StaticRelocations.expand (new.getD old) f = .ok x → TlsLower.lower x.1 x.2 = .ok y → StaticVersion.rewrite spelt y.1 y.2 = .ok last → Prepared o old last

/-- All files of a request. Those of the last archives may stay unused. -/
def Contents (d : Demand) (files : List ByteArray) : Prop :=
  ∃ ms, archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms ∧
    files = d.request.regular ++ ms

/-- A file of the command, or a member of one of its archives. -/
def Supplies (files : Files) (args : List String) (b : ByteArray) : Prop :=
  ∃ s src script, (interpret args : Snapshot State).run files = .ok s ∧
    (s.job.read : Snapshot _).run files = .ok (src,script) ∧
    ∃ f ∈ ScriptSource.filesOf src.files, ∃ a, files.read f.1 = some a ∧ ∃ mode, Stored mode a b

/-- The reference selects an object that Bald refuses. -/
def Damaged (files : Files) (args : List String) (d : Demand) : Prop :=
  ∃ b s, Supplies files args b ∧ Unfit b ∧ (interpret args : Snapshot State).run files = .ok s ∧
    ∃ held n new i ps, Contents d held ∧ held[n]? = some new ∧ Prepared s.job.finish b new ∧
    (∃ ms a, archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms ∧
      decodeWith d.request.regular ms d.request.options d.reading = .ok (i,ps,a)) ∧
    some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot

/-- Bald is equivalent to the reference on static x86-64 links. Files are
fixed during a link, so files and arguments determine both outputs. Other
linkers accept some programs that the reference refuses, such as one
without an entry point, so acceptance is not symmetric. The claim is
about links that meet the condition `on`. -/
structure EquivalentIf (on : Files → List String → Prop) (bald : Linker) : Prop where
  /-- Bald links what the reference links, if the objects and their mergeable
  sections are well formed, every field can reach its target, and nothing is
  missing from the sections that only Bald and GNU ld keep. -/
  accepts : ∀ files args d, on files args → Asks files args d →
    (freestanding files args).isSome → (bald files args).isSome ∨ Crowded d ∨ Unmergeable d ∨
      Spared.Strands d.reading d.request ∨ Damaged files args d
  /-- Bald refuses inputs that contradict each other. -/
  refuses : ∀ files args d, on files args → Asks files args d →
    Broken.Contradicts d.reading d.request → bald files args = none
  /-- Both outputs are the program that the command describes. -/
  agrees : ∀ files args d a b, on files args → Asks files args d →
    freestanding files args = some a → bald files args = some b → Meets d a ∧ Meets d b

/-- The same for every link. -/
abbrev Equivalent := EquivalentIf fun _ _ => True

private theorem link_steps (files : Files) (args : List String) :
    (Command.linkFreestanding args : Snapshot ByteArray).run files =
      ((interpret args : Snapshot State).run files >>= fun s =>
        (s.job.retained : Snapshot Command.Job).run files >>= fun j => (j.freestanding : Snapshot Planned).run files >>= fun p =>
          (Disk.lift (p.build fixedBytes) : Snapshot LinkFinish.Outcome).run files >>= fun x => .ok x.file) := rfl

/-- Without --retain-symbols-file there is no list of names to read. -/
theorem retained_same (files : Files) {j : Command.Job} (absent : "--retain-symbols-file" ∉ j.given) :
    (j.retained : Snapshot Command.Job).run files = .ok j := by
  have : j.given.contains "--retain-symbols-file" = false := by simpa using absent
  unfold Job.retained
  rw [this]; rfl

/-- The output extends the image that the writers of stage 6 checked. -/
theorem reference_link {files args d b} (asks : Asks files args d)
    (ok : freestanding files args = some b) :
    ∃ own, LinkDelta.Frontend.fresh (.regular d.request d.mode) = .ok own ∧ LinkFinish.Extends own b := by
  obtain @⟨words,s,_,_,p,r,mode,_,_,read,shared,_,_,_,planned,static,_,_⟩ := asks
  have same := retained_same files fun mem => shared _ mem (by decide +kernel)
  have built : ∃ x, p.build fixedBytes = .ok x ∧ x.file = b := by
    unfold freestanding at ok
    rw [link_steps,read] at ok
    simp only [Bind.bind,Except.bind,same,planned] at ok
    cases h : p.build fixedBytes with
    | error => rw [h] at ok; cases ok
    | ok x => rw [h] at ok; cases ok; exact ⟨x,rfl,rfl⟩
  obtain ⟨x,built,rfl⟩ := built
  unfold Planned.build at built
  rw [static] at built
  obtain ⟨own,fresh,ran⟩ := LinkEdit.bind_read built
  exact ⟨own,fresh,LinkFinish.Stage.run_extends ran⟩

theorem reference_meets {files args d b} (asks : Asks files args d)
    (ok : freestanding files args = some b) : Meets d b := by
  obtain ⟨own,built,extends_⟩ := reference_link asks ok
  refine ⟨own,extends_,?_⟩
  obtain ⟨mode,r,index,named⟩ := d
  cases mode with
  | runtime => exact .inl built
  | ordinary => exact .inl built

theorem reference_refuses {files args d} (asks : Asks files args d)
    (bad : Broken.Contradicts d.reading d.request) : freestanding files args = none := by
  cases h : freestanding files args with
  | none => rfl
  | some b =>
    obtain ⟨own,built,_⟩ := reference_link asks h
    obtain ⟨mode,r,index,named⟩ := d
    cases mode with
    | ordinary => exact (Broken.ordinary built bad).elim
    | runtime => exact (Broken.runtime built bad).elim

theorem reference_equivalent : Equivalent freestanding where
  accepts _ _ _ _ _ ok := .inl ok
  refuses _ _ _ _ := reference_refuses
  agrees _ _ _ _ _ _ asks left right := ⟨reference_meets asks left,reference_meets asks right⟩

/-- The audit establishes the claim for a single image, given the order,
which it checks while it locates the sections. Checking files from any
linker therefore tests the same property that is to be proved for every
input. -/
theorem audited {r named b stripped l} (ok : Entities.audit r b stripped = .ok l)
    (ordered : ∀ j, Source r b l j → Order.Kept named j l b) :
    Realizes r named b := by
  have done {j} (src : Source r b l j) (file : SectionBounds.Loaded j l b) : Realizes r named b :=
    .inr ⟨j,l,src,.loaded file,ordered j src⟩
  rcases Entities.audited ok with plain | ⟨p,found,safe,file⟩
  · rcases SectionBounds.audited plain with ⟨p,found,file⟩ | ⟨p,found,file⟩
    · exact done (.mapped found) file
    · exact done (.bounded found) file
  · exact done (.divided (.mapped found) safe.2) file

theorem audited_runtime {r named b stripped x index} (_ : Frames.Audit.audit r b stripped = .ok x)
    (plain : x.input.reserved.options.script = none)
    (ordered : Order.Kept named x.input.job x.verified.layout b) :
    RealizesRuntime r named index b :=
  .inr ⟨x.input,x.ready,⟨x.verified.pooled plain ordered index⟩⟩

end LinkReference.Equivalence
