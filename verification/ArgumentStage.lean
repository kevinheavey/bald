import LinkReferenceSystemEquivalence

/-! What reading a command owes to the later stages, for every kind of x86-64 output. `Settings` is what Bald keeps of the options of a
command, before it looks at any file. `Agrees` compares it with the `Options` that the Lean linker makes of the same command. It is computed, and
[the test](argument_stage.py) runs it on what Bald's parser returns.

The inputs are not part of this. Stream 90 compares them for all kinds of output, in the words of `Job`. -/
namespace SystemLink.Stages
open Std

/-- The options of a command that decide what the output means. What a linker may choose anyway, such as `--sort-common`, is not here.
Names have one character for each byte, as `CoreLink.named` makes them. `loader`, `paths`, `tags`, `wraps` and `excluded` are the text of the command. -/
structure Settings where
  kind : Output := .exec
  lazy : Bool := false
  /-- The interpreter, if the command names one. -/
  loader : Option String := none
  soname : Option String := none
  /-- The entry point, if the command names one. -/
  entry : Option String := none
  init : String := "_init"
  fini : String := "_fini"
  /-- Names after `-u`. The entry point can be among them. -/
  undefined : List String := []
  /-- Names after `--require-defined`. -/
  required : List String := []
  /-- The values of all `-rpath` options. -/
  paths : List String := []
  newTags : Bool := true
  now : Bool := false
  relro : Bool := true
  packed : Bool := false
  gnuHash : Bool := true
  sysvHash : Bool := true
  frameHeader : Bool := false
  /-- The size of the build ID. -/
  buildId : Option Nat := none
  gc : Bool := false
  exportDynamic : Bool := false
  keepExported : Bool := false
  binding : Symbolic := .none
  exportData : Bool := false
  /-- `-Bsymbolic` in LLD mode, which marks the library even with a list. -/
  marked : Bool := false
  strictVersions : Bool := false
  /-- An undefined name in an object is an error. -/
  checksObjects : Bool := true
  /-- So is one in a library. -/
  checksLibraries : Bool := true
  /-- Whether the stack is for code, if the command says so. -/
  stackCode : Option Bool := none
  page : Nat := 4096
  /-- Bits of DT_FLAGS_1. -/
  flags1 : Nat := 0
  origin : Bool := false
  /-- Tags that name something, such as DT_AUDIT, in the order of the command. -/
  tags : List (Nat × String) := []
  stack : Nat := 0
  ibt : Bool := false
  shstk : Bool := false
  base : Option Nat := none
  copies : Bool := true
  weakNull : Bool := false
  retpoline : Bool := false
  multiple : Bool := false
  unique : Bool := true
  /-- `-z unique`, a bit of DT_GNU_FLAGS_1. -/
  lone : Bool := false
  /-- `--defsym` with a number. -/
  values : List (String × Int) := []
  /-- `--defsym` with another name. -/
  aliases : List (String × String) := []
  /-- Names after `--ignore-unresolved-symbol`. -/
  ignored : List String := []
  /-- Names after `--wrap`. -/
  wraps : List String := []
  /-- Archives after `--exclude-libs`, or `ALL`. -/
  excluded : List String := []
  /-- What `--sort-section` sorts by. -/
  order : Option SortKey := none
  /-- What the version script says about a name: whether it hides it, and the version that it gives. -/
  version : String → Bool × Option String := fun _ => (false,none)
  /-- An option or a list exports the name. -/
  listed : String → Bool := fun _ => false

namespace Settings
variable (s : Settings) (o : Options) (f : LinkFinish.Options)

/-- What the script of the Lean linker says about a name. -/
def versionOf (name : String) : Bool × Option String :=
  match o.versions.select (letters name) none with
  | none => (false,none)
  | some r => (r.hidden,if r.hidden || r.version.isEmpty then none else some (ofLetters r.version))

/-- Two lists have the same members. -/
def alike [BEq α] (a b : List α) : Bool := a.all b.contains && b.all a.contains

/-- What each name stands for in the end: the last definition counts. -/
def last (l : List (String × α)) : List (String × α) := (l.map (·.1)).eraseDups.filterMap fun name => (l.reverse.lookup name).map (name,·)

/-- The options are those of the Lean linker. It keeps the last two apart, because it applies them when it reads the inputs. Only a file can say what a stack is for if the command doesn't. -/
def conditions : List (String × Bool) :=
  let shared := o.kind == .shared
  [("kind",s.kind == o.kind),
  -- A program without a loader can name one, too.
  ("loader",o.interp.all fun path => s.loader.all (· == path)),
  ("soname",!shared || s.soname == o.soname),("entry",s.entry == if o.needsEntry then o.entry else none),
  ("init",s.init == o.init),("fini",s.fini == o.fini),("undefined",o.undefined.all s.undefined.contains && s.undefined.all fun n => o.undefined.contains n || !shared && n == o.entry.getD "_start" || shared && o.entry == some n),("required",alike s.required o.required),
  ("paths",(if s.paths.isEmpty then [] else [CoreLink.named (LinkReference.System.together s.paths)]) == o.runpaths),("new tags",s.newTags == o.newTags),
  ("now",s.now == o.now),("relro",s.relro == o.relro),("packed relocations",s.packed == o.relr),
  ("GNU hash table",s.gnuHash == o.gnuHash),("old hash table",s.sysvHash == o.sysvHash),("frame header",s.frameHeader == o.frameHeader),
  ("build ID",s.buildId == o.buildId),("section collection",s.gc == o.gc),("exports",shared || s.exportDynamic == o.exportDynamic),
  ("kept exports",s.keepExported == o.keepExported),("binding",s.binding == o.symbolic),("exported data",s.exportData == o.exportData),("own names first",s.marked == o.marked),
  ("strict versions",s.strictVersions == o.versionsDefined),
  ("undefined names",s.checksObjects == if shared then o.defs else !o.tolerant),
  ("undefined names of libraries",s.checksLibraries == !o.loose.getD shared),
  ("stack for code",s.stackCode.all (· == o.execStack)),("page size",s.page == o.pageSize),("flags",s.flags1 == o.flags1),
  ("origin",s.origin == o.origin),("tags",alike ((LinkReference.System.auditors s.tags).map fun (n,x) => (n,CoreLink.named x)) o.tags),("stack size",s.stack == o.stack),
  ("processor features",(if s.ibt then 1 else 0)+(if s.shstk then 2 else 0) == o.forced &&& 3),("base",s.base == o.base),
  ("copies",s.copies == o.copies),("weak names",s.weakNull == o.weakNull),("retpolines",s.retpoline == o.retpoline),
  ("repeated definitions",s.multiple == o.multiple),("unique symbols",s.unique == o.unique),("unique library",s.lone == o.lone),
  ("values",last s.values == last (o.definitions.filterMap fun d => if d.target.isNone then some (d.name,d.value) else none)),
  ("aliases",last s.aliases == last (o.definitions.filterMap fun d => d.target.map (d.name,·))),
  -- A library that can leave names undefined needs no list of them.
  ("ignored names",shared && !o.defs || alike s.ignored o.ignored),
  ("wrapped names",alike s.wraps (f.wrap.map fun n => String.fromUTF8! n)),("excluded archives",alike s.excluded f.excludeLibs),
  ("order of sections",s.order == o.order)]

/-- All options agree. -/
def Agrees : Prop := ∀ x ∈ s.conditions o f, x.2 = true

/-- So do the version script and the lists, about every name. -/
structure Patterns : Prop where
  versions : ∀ name, s.version name = versionOf o name
  listed : ∀ name, s.listed name = SystemLink.listed o name

/-- The Lean linker makes the options `own` and the settings for reading inputs `f` of this command. The program is for x86-64: other machines
have other pages, and without `-m` only the inputs say which machine it is. -/
def AskedFor (inv : LinkReference.Invocation) (files : CoreLink.Files) (args : List String) (own : Options) (f : LinkFinish.Options) : Prop :=
  ∃ j src o inputs, LinkReference.Equivalence.HandsFor inv files args j ∧ (LinkReference.System.opened j : CoreLink.Snapshot _).run files = .ok (src,o,inputs) ∧
    LinkReference.System.informed j o inputs = .ok own ∧ j.finish = f ∧ own.machine = .x86

/-- The claim for system links is about commands that `Asked` describes. In particular, `Covers` says that their program is for x86-64. -/
theorem asked_of_asks {inv : LinkReference.Invocation} {files : CoreLink.Files} {args : List String} {p : Meaning.Selection} (asks : LinkReference.Equivalence.AsksSystemFor inv files args p) :
    ∃ own f, AskedFor inv files args own f := by
  obtain ⟨hands,opened,selected,covers,_⟩ := asks
  unfold LinkReference.System.program at selected
  obtain ⟨⟨_,_,_⟩,again,selected⟩ := LinkReference.System.snap_ok.mp selected
  cases opened.symm.trans again
  obtain ⟨own,informed,selected⟩ := CoreLink.bind_ok.mp (LinkReference.System.lift_ok.mp selected)
  obtain ⟨⟨fate,index⟩,settled,selected⟩ := CoreLink.bind_ok.mp selected
  obtain ⟨⟨last,atoms⟩,trimmed,selected⟩ := CoreLink.bind_ok.mp selected
  cases selected
  obtain ⟨_,_,trimmed⟩ := trim_exact trimmed
  refine ⟨own,_,_,_,_,_,hands,opened,informed,rfl,?_⟩
  simp only [Meaning.Covers,Bool.and_eq_true,beq_iff_eq] at covers
  rw [← covers.1,trimmed.options]
  exact (settled_options settled).1.symm

/-- The original argument proof starts in GNU mode. A driver must also report the actual archive policy. -/
def AgreesFor (inv : LinkReference.Invocation) (settings : Settings) (own : Options) (finish : LinkFinish.Options) : Prop :=
  match inv with
  | .gnu => settings.Agrees own finish
  | .driver _ => settings.lazy = own.lazy ∧ settings.Agrees own finish

/-- What stream 128 proves about the parser. `Sized` says that the command fits into the memory of Bald's lists. -/
structure ClaimFor (inv : LinkReference.Invocation) (read : CoreLink.Files → List String → Option Settings) (Sized : CoreLink.Files → List String → Prop) : Prop where
  sound : ∀ files args own f s, Sized files args → AskedFor inv files args own f → read files args = some s → AgreesFor inv s own f
  complete : ∀ files args p, LinkReference.Equivalence.AsksSystemFor inv files args p → Sized files args → (read files args).isSome

/-- The same about version scripts and lists, whose reader and patterns are a job of their own. -/
structure PatternClaimFor (inv : LinkReference.Invocation) (read : CoreLink.Files → List String → Option Settings) : Prop where
  sound : ∀ files args own f s, AskedFor inv files args own f → read files args = some s → s.Patterns own

abbrev Asked := AskedFor .gnu
abbrev Claim := ClaimFor .gnu
abbrev PatternClaim := PatternClaimFor .gnu

end Settings
end SystemLink.Stages
