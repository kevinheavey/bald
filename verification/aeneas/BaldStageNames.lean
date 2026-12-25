import BaldStage
import LinkReferenceTargets

/-! Stages 79 to 82, 86 and 90: which objects, definitions and sections
take part in a link. The reference has several names of its own to choose
from, so the statements about names and live sections hold for every set
of options that Offers allows. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open CoreLink (Disk Files Snapshot)
variable {σ : Type} [Foreign σ]

/-! ## Stage 90: from arguments to inputs -/

/-- The contents of the files that the command names. The tree has the
groups of the command and of library scripts. -/
inductive Opens (files : Files) : ScriptSource.Argument → Sequence.Tree Given → Prop
  | file {path flags b} : files.read path = some b → Opens files (.file path flags) (.leaf ⟨path,flags.whole,b⟩)
  /-- Objects between --start-lib and --end-lib act like the members of an archive. -/
  | lib {xs a ms} : (ScriptSource.filesOf xs).map Prod.fst = ms.map Prod.fst →
      (∀ m ∈ ms, files.read m.1 = some m.2) → LinkEdit.Archives.collect ms = .ok a →
      Opens files (.lib xs) (.leaf ⟨"",false,a⟩)
  | group {xs ts} : List.Forall₂ (Opens files) xs ts → Opens files (.group xs) (.group ts)

/-- The same options in both programs. -/
structure SameOptions (x : Settings) (j : Command.Job) : Prop where
  entry : x.entry = j.options.start.bytes
  forced : x.forced = j.options.forced.map SymbolName.bytes
  defined : x.defined = j.options.definitions.map fun a => (a.name.bytes,a.value)
  gc : x.gc = j.gc
  index : x.index = j.frameHeader
  finish : x.finish = j.finish

/-- Stage 90. Bald opens the files that the command names, in order, and
reads the options as the reference does. -/
def Arguments (files : Files) (args : List String) (x : Settings) (xs : List (Sequence.Tree Given)) : Prop :=
  ∃ s src script, (Command.interpret args : Snapshot Command.State).run files = .ok s ∧
    (s.job.read : Snapshot _).run files = .ok (src,script) ∧
    SameOptions x s.job ∧ List.Forall₂ (Opens files) src.files xs

/-! ## Stage 81: definitions -/

/-- What the reference reads for one choice of its own names. -/
structure Decoded (d : Demand) (opt : LinkOptions) (i : Input) (ps : List Part) : Prop where
  read : ∃ ms a, archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms ∧
    decodeWith d.request.regular ms opt d.reading = .ok (i,ps,a)

/-- The linker defines exactly these names itself. -/
def Supplied (d : Demand) (own : List Nat → Prop) (opt : LinkOptions) : Prop :=
  ∃ defs hidden, opt = {d.request.options with definitions := d.request.options.definitions ++ defs, hidden} ∧
    (∀ a ∈ defs, Broken.Reserved a.name) ∧ ∀ n, own n ↔ ∃ a ∈ defs, a.name.bytes = n

/-- The options that the reference can end up with. -/
inductive Offers (d : Demand) (own : List Nat → Prop) : LinkOptions → Prop
  | plain : Offers d own d.request.options
  | chosen {c j} : d.mode = .ordinary → Named.Resolves d.request c j → Offers d own (c.request d.request).options
  | supplied {opt} : Supplied d own opt → Offers d own opt

/-- The section with this ID belongs to a group that lost, or it is an
associated section (SHF_LINK_ORDER) of one that Bald drops. The reference
has no list of the second kind. It refuses the link if live code needs one. -/
inductive Lost (i : Input) (ps : List Part) : Nat → Prop
  | group {id} : id ∈ discarded i → Lost i ps id
  | follower {p id} : p ∈ ps → p.block.linkOrder = some id → Lost i ps id → Lost i ps p.block.id

/-- The reference counts this definition, although the program cannot
contain it: its section is lost, or the linker leaves it out (SHF_EXCLUDE). -/
def Unplaced (i : Input) (ps : List Part) (t : Defn) : Prop :=
  Lost i ps t.sectionId ∨
    (t.sectionId % LinkIndex.stride < 2^32 ∧ t.sectionId ≠ 0 ∧ ∀ p ∈ ps, p.block.id ≠ t.sectionId)

/-- The symbol `s` of a file of Bald is the definition `t` of the reference: it has the same value, section and size. -/
def StandsFor (us : List (Parsed σ)) (m : Match) (s : bald_input_types.InputSymbolId) (t : Defn) : Prop :=
  ∃ u x v k, us[s.file.val]? = some u ∧ u.file.symbols.val[s.sym.val]? = some x ∧ v.val = s.sym.val ∧ u.file.sym_shndx v = .ok k ∧
    t.value = x.st_value.val ∧
    ((t.sectionId = m.section s.file.val (index x k.val) ∧ t.size = x.st_size.val) ∨
      -- Bald accepts two absolute definitions with one value. The reference refuses them.
      (index x k.val = inputAbs ∧ t.sectionId % LinkIndex.stride = inputAbs))

/-- The definition that Bald binds a name to is the winner of the reference. -/
def SameDefinition (us : List (Parsed σ)) (m : Match) (i : Input) (ps : List Part) (n : List Nat) :
    bald_resolve_types.Definition → Prop
  | .Section s => ∃ t, oracle i (key n) = some t ∧ StandsFor us m s t
  | .Common size align => ∃ t, oracle i (key n) = some t ∧ t.value = 0 ∧ t.size = size.val ∧
      -- The reference allocated it.
      t.sectionId = LinkIndex.inputCommon + LinkIndex.stride * key n ∧
      ∃ p ∈ ps, p.block.id = t.sectionId ∧ p.size = size.val ∧ p.zeroFill = true ∧
        max 1 p.alignment = max 1 align.val
  | .Absolute value _ _ _ => ∃ t, oracle i (key n) = some t ∧ t.value = value.val ∧
      ∀ p ∈ ps, p.block.id ≠ t.sectionId
  -- The reference defines only names that the program needs.
  | .LinkerDefined => ∀ t, oracle i (key n) = some t → ∀ p ∈ ps, p.block.id ≠ t.sectionId
  -- The reference can define such a name as zero, for example __start_x
  -- without a section x.
  | .WeakUndef | .DeferredUndef | .Dynamic .. | .DiscardedCommon _ => ∀ t, oracle i (key n) = some t →
      t.value = 0 ∧ ∀ p ∈ ps, p.block.id ≠ t.sectionId

/-- A definition of the name in an object of the reference, which the program can contain. -/
def Remains (i : Input) (ps : List Part) (n : List Nat) (e : Defn) : Prop :=
  (∃ o ∈ LinkResolve.select i, e ∈ o.defs) ∧ e.key = key n ∧ ¬Unplaced i ps e

/-- The global of a symbol. Local symbols have none. -/
def Binding.of (b : Binding σ) (us : List (Parsed σ)) (file sym : Nat) : Option (bald_resolve_types.Global (σ := σ)) := do
  let u ← us[file]?
  if sym < u.file.first_global.val then none else
  let ids ← b.files[file]?
  b.globals[(← ids[sym - u.file.first_global.val]?).val]?

/-- The names that Bald defines itself. -/
def Binding.Own (b : Binding σ) (n : List Nat) : Prop :=
  ∃ g ∈ b.globals, g.def = .LinkerDefined ∧ ∃ s, bald_resolve_types.Global.impl.name g = .ok s ∧ n = s.val.map (·.val)

/-- The program cannot contain the winner of the reference, for example because its section is excluded. Bald ignores such
definitions. If it takes another one from a file, that is one of the rest, and a strong one if the rest has any. -/
def Passes (us : List (Parsed σ)) (m : Match) (i : Input) (ps : List Part) (n : List Nat) (def_ : bald_resolve_types.Definition) : Prop :=
  ∃ t, oracle i (key n) = some t ∧ Unplaced i ps t ∧ ∀ s, def_ = .Section s →
    ∃ e, Remains i ps n e ∧ StandsFor us m s e ∧ ∀ e', Remains i ps n e' → e'.weak = false → e.weak = false

/-- Stage 81. Every name has the same winner in both programs, and the
same COMDAT groups lose. A name that Bald leaves undefined has no winner
once the linker's own names are fixed. -/
structure Bound (d : Demand) (raw : List ByteArray) (us : List (Parsed σ)) (m : Match) (b : Binding σ)
    (opt : LinkOptions) (i : Input) (ps : List Part) : Prop where
  names : ∀ file sym s, SameUse d raw m file sym s → s.binding ≠ 0 →
    ∃ g, b.of us file sym = some g ∧ (SameDefinition us m i ps s.name g.def ∨ Passes us m i ps s.name g.def)
  undefined : Supplied d b.Own opt → ∀ g ∈ b.globals, (g.def = .WeakUndef ∨ g.def = .DeferredUndef) →
    ∀ s, bald_resolve_types.Global.impl.name g = .ok s →
      ∀ t, oracle i (key (s.val.map (·.val))) = some t → Unplaced i ps t
  /-- Tables of relocations have no part and no number of their own in the reference. A number that the file does not have
  could stand for a section of another file. -/
  groups : ∀ file sec u, us[file]? = some u → sec < u.file.sections.val.length → (∃ p ∈ ps, p.block.id = m.section file sec) →
    (m.section file sec ∈ discarded i → b.dropped file sec = true) ∧
    (b.dropped file sec = true → Lost i ps (m.section file sec))

/-- Two sections of one number are in the same file and have the same number there. -/
theorem Match.same {m : Match} (distinct : m.slots.Nodup) {file sec file' sec' : Nat} (here : file < m.slots.length)
    (there : file' < m.slots.length) (small : m.place file sec < 2^32) (small' : m.place file' sec' < 2^32)
    (eq : m.section file sec = m.section file' sec') : file = file' ∧ m.place file sec = m.place file' sec' := by
  unfold Match.section at eq
  obtain ⟨slot,same⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride; omega)).mp eq
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem here,List.getElem?_eq_getElem there,Option.getD_some] at slot
  exact ⟨(List.Nodup.getElem_inj_iff distinct).mp slot,same⟩

/-! ## Stage 82: live sections -/

/-- The parts that the reference keeps when it starts from this entry. -/
def alive (gc : Bool) (opt : LinkOptions) (i : Input) (ps : List Part) (start : Defn) : List Part :=
  keptBy (Broken.rooted gc opt i ps start) (winners i).find Part.block ps

/-- Each follower (SHF_LINK_ORDER) that the reference keeps has an owner that it keeps. The reference refuses any other link: `owned_of_select` in LiveTables derives this for every program that it accepts. -/
def Owned (gc : Bool) (opt : LinkOptions) (i : Input) (ps : List Part) (start : Defn) : Prop :=
  ∀ p ∈ alive gc opt i ps start, ∀ id, p.block.linkOrder = some id → ∃ q ∈ alive gc opt i ps start, q.block.id = id

/-- Stage 82. Bald keeps every section that the reference keeps, and the
others that GNU ld keeps. Like GNU ld it drops a follower of a lost section, and so what only that follower refers to.
The reference refuses such a link (`Owned`). Unwind records follow their functions, so they are
the business of stage 88. -/
structure Live (d : Demand) (us : List (Parsed σ)) (opt : LinkOptions) (m : Match) (live : Nat → Nat → Bool)
    (i : Input) (ps : List Part) : Prop where
  kept : ∀ start, (winners i).find (key opt.start.bytes) = some start →
    Owned d.request.gc opt i ps start →
    ∀ p ∈ alive d.request.gc opt i ps start, p.block.unwind = false →
      ∀ file sec, file < m.slots.length → p.block.id = m.section file sec → live file sec = true
  extra : d.request.gc = true → ∀ start, (winners i).find (key opt.start.bytes) = some start →
    ∀ ms, archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms →
      ∀ p ∈ ps, p.block.unwind = false → ∀ file sec u, us[file]? = some u → sec < u.file.sections.val.length →
        p.block.id = m.section file sec → live file sec = true →
          Spared.Keeps (d.request.regular ++ ms) i (Spared.words opt) (alive d.request.gc opt i ps start) p.block.id

/-! ## The selected program -/

/-- The parts that one request selects, in the form that a layout needs. -/
structure Target where
  /-- Code and data, without thread-local parts and unwind records. -/
  job : LinkObjects.Job
  /-- The input of the runtime writer. Ordinary links have none. -/
  runtime : Option Frames.Audit.Input
  /-- Names such as _end have suitable values in this layout. -/
  placed : Layout → List LinkReference.Program → Prop

inductive Selects (d : Demand) : Target → Prop
  | ordinary {c j} : d.mode = .ordinary → Named.Resolves d.request c j →
      Selects d ⟨Named.unframed j,none,fun l ps => Named.Placed c j l ps ∧
        ∀ p ∈ j.parts, p.block.unwind = true → ∀ y ∈ l, y.id ≠ p.block.id⟩
  | runtime {x} : d.mode = .runtime → Frames.Audit.prepare d.request = .ok x →
      Selects d ⟨x.job,some x,fun _ _ => True⟩

def Target.tls (t : Target) : List Part := (t.runtime.map (·.tls)).getD []

/-- The program with its thread-local parts, before a layout decides where they go. -/
def Target.all (t : Target) : LinkObjects.Job :=
  match t.runtime with
  | none => t.job
  | some x => {t.job with
      parts := t.job.parts ++ x.tls
      source := {t.job.source with blocks := (t.job.parts ++ x.tls).map Part.block, gc := false}}

def Target.records (t : Target) : List Frames.Record := (t.runtime.map (·.records)).getD []

/-- Stages 80 to 82 describe this program. -/
structure Knows (x : Settings) (d : Demand) (raw : List ByteArray) (us : List (Parsed σ)) (m : Match)
    (b : Binding σ) (live : Nat → Nat → Bool) (t : Target) : Prop where
  selects : Selects d t
  world : ∃ opt i ps, Offers d b.Own opt ∧ Decoded d opt i ps ∧ t.job.source.input = i ∧
    SameFiles x d raw m i ∧ Bound d raw us m b opt i ps ∧ Live d us opt m live i ps ∧
    ∃ start, (winners i).find (key opt.start.bytes) = some start ∧ t.job.start = start ∧
      ∀ p ∈ t.job.parts ++ t.tls, p ∈ alive d.request.gc opt i ps start ∧ p.block.unwind = false

/-! ## Stage 86: relocations -/

export LinkReference.Targets (blank)

/-- Each live field has a target in the program, also in thread-local data. The
reference checks this while it selects the program, so it holds for every
target (`Selects.scanned`). -/
structure Scanned (t : Target) : Prop where
  sound : LinkResolve.Sound t.job.source.input
  covered : covers t.all.source (blank t.job (t.job.parts ++ t.tls)) (oracle t.job.source.input) = true
  /-- Fields of thread-local data lie inside their parts. -/
  contained : ∀ x, t.runtime = some x → ∀ block, Contained (Tls.Audit.withParts x.job x.tls block)

end BaldStage
