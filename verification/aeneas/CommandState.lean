import CommandInputs
import CommandTables

/-! The parts of Bald's state that covered options change, what the reference does with each of these options,
and when the two programs agree (`Carries`). -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandTables CommandInputs
namespace CommandOptions
variable {σ : Type} [Foreign σ]

/-- The parts of the parser's state that these options change. -/
structure Bald (σ : Type) [Foreign σ] where
  input : bald_args_state.InputState
  stack : alloc.vec.Vec bald_args_state.SavedInputState
  common : bald_args_state.CommonState
  layout : bald_args_state.ElfLayoutState
  link : bald_args_state.ElfLinkState
  dynamic : bald_args_state.ElfDynamicState
  macho : bald_args_macho.MachoArgs
  optimization : bald_args_state.OptimizationState

inductive Kinds : Kind → bald_args_output_mode.Gnu → Prop
  | executable (b : Bool) : Kinds .executable (.Executable b)
  | pie (b : Bool) : Kinds .pie (.Pie b)
  | shared : Kinds .shared .Shared
  /-- After `-r` the reference keeps this kind, and `finish` says so. -/
  | relocatable (b : Bool) : Kinds .executable (.Relocatable b)

/-- Whether the output is an object file. -/
def partly : bald_args_output_mode.State → Bool
  | .Gnu (.Relocatable _) => true
  | _ => false

/-- Whether -shared came. Its rules about undefined names stay if another kind of output follows. -/
def shared : bald_args_output_mode.State → Bool
  | .Gnu .Shared => true
  | .Gnu (.Executable b) | .Gnu (.Pie b) | .Gnu (.Relocatable b) => b
  | _ => false

/-- A path is the bytes of its text. -/
def Path (p : List Std.U8) (w : String) : Prop := ∃ a, Text a w ∧ p = a.val

/-- The text of a path. -/
def named (p : List Std.U8) : String := (String.fromUTF8? ⟨(p.map fun b => b.val.toUInt8).toArray⟩).getD ""

theorem named_text {a : Str} {w : String} (h : Text a w) : named a.val = w := by
  unfold Text alloc.string.String.Insts.CoreConvertFromShared0Str.from at h
  unfold named
  split at h
  · rename_i e
    simp only [ok.injEq] at h
    rw [e,h]; rfl
  · simp at h

/-- Both name the same symbol. -/
def Symbol (v : alloc.vec.Vec Std.U8) (n : LinkObjects.SymbolName) : Prop := v.val.map (·.val) = n.bytes

/-- An entry option replaces the default start on both sides. -/
def Start (e : bald_args_common.EntryPoint) (j : Job) : Prop :=
  if j.explicitEntry then ∃ x, e = .CommandLine x ∧ symbol x = .ok j.options.start else e = .DriverDefault

/-- The reference has no name for SHA-256. -/
def hashed : bald_args_elf_formats.BuildIdHash → Option LinkFinish.BuildId
  | .Sha1 => some .sha1
  | .Md5 => some .md5
  | .Fast => some .fast
  | .Sha256 => none

/-- The build ID that Bald writes. -/
def identity : bald_args_build_id.Selection → Option LinkFinish.BuildId
  | .Selected (.Hash h) => hashed h
  | .Selected (.Uuid _) | .Random => some .uuid
  | .Selected (.Hex b) => some (.bytes ⟨(b.val.map (·.val.toUInt8)).toArray⟩)
  | .Disabled | .IgnoredStyle | .Invalid _ => none

/-- What `--icf` asks for. -/
def folding : bald_args_state.IcfRequest → Option Bool
  | .Mode .None => none
  | .Mode .Safe | .SafeThunks => some false
  | .Mode .All => some true

/-- The text of the note that describes a package, which Bald's parser reads after the last word. -/
def describing (text : Option String) : Option ByteArray := text.bind fun x =>
  if x.isEmpty then none else match LinkFinish.readPackage false x with
    | .ok package => package
    | .error _ => none

/-- What Bald's options ask of the parts of the file that no loader reads, and what to fold. -/
def finishing (b : Bald σ) : LinkFinish.Options where
  buildId := identity b.layout.build_id
  strip := if b.common.args.strip_all then .all else if b.common.args.strip_debug then .debug else .nothing
  discard := if b.common.args.discard_locals then .all else match b.common.args.temporaries with
    | .OutsideMerge => .merged
    | .None => .temporaries
    | .All => .nothing
  relocatable := partly b.common.mode
  emitRelocs := b.optimization.args.emit_relocs
  icf := folding b.common.icf
  printFolds := b.layout.args.print_icf_sections
  wrap := b.dynamic.args.wrap.val.map LinkEdit.ascii
  keepUnique := b.layout.args.keep_unique.val.map LinkEdit.ascii
  compress := match b.layout.args.compress_debug with
    | .None => false
    | .Zlib | .Zstd => true
  excludeLibs := b.dynamic.args.exclude_libs.val
  map := if b.common.print_map then some "-" else b.common.args.map_file.map named
  package := describing b.layout.args.package_metadata

/-- What a keyword of `-z` asks for: a setting on or off, or something of the loader. -/
inductive Word
  | switch (s : bald_args_z_switches.Switch) (on : Bool)
  | defs | undefs | muldefs | origin | noDelete | noOpen
  /-- Other bits of DT_FLAGS_1. -/
  | mark (bits : Nat)
  | feature (f : bald_args_z_words.feature.Feature)
  | page (size : Nat) | stack (size : Nat)
  /-- The bit of DT_GNU_FLAGS_1. -/
  | lone (on : Bool)
  /-- Bald notes this word of LLD for a warning. The reference reads `force-ibt` in LLD mode. -/
  | ignored (forced : Bool)

def Word.skipped : Word → Bool
  | .ignored _ => true
  | _ => false

/-- The covered keywords of `-z`. The reference ignores those that only ask for what it always does. -/
def keywords : List (String × Word) :=
  [("now",.switch .Now true),("lazy",.switch .Now false),("relro",.switch .Relro true),("norelro",.switch .Relro false),
   ("nocopyreloc",.switch .CopyRelocs false),("execstack",.switch .ExecutableStack true),
   ("noexecstack",.switch .ExecutableStack false),("pack-relative-relocs",.switch .RelativeRelocs true),
   ("nopack-relative-relocs",.switch .RelativeRelocs false),("combreloc",.switch .CombineRelocs true),
   ("nocombreloc",.switch .CombineRelocs false),("text",.switch .PureText true),("notext",.switch .PureText false),
   ("textoff",.switch .PureText false),("sectionheader",.switch .SectionHeaders true),("rela",.switch .ImplicitAddends false),
   ("keep-text-section-prefix",.switch .TextSectionPrefix true),
   ("nokeep-text-section-prefix",.switch .TextSectionPrefix false),("nostart-stop-gc",.switch .StartStopGc false),
   ("dynamic-undefined-weak",.switch .DynamicUndefinedWeak true),("nodynamic-undefined-weak",.switch .DynamicUndefinedWeak false),
   ("defs",.defs),("undefs",.undefs),("muldefs",.muldefs),("origin",.origin),("nodelete",.noDelete),
   ("nodlopen",.noOpen),("global",.mark 0x2),("loadfltr",.mark 0x10),("initfirst",.mark 0x20),("interpose",.mark 0x400),
   ("nodefaultlib",.mark 0x800),("nodump",.mark 0x1000),("globalaudit",.mark 0x1000000),
   ("ibt",.feature .Landing),("ibtplt",.feature .LandingPlt),("shstk",.feature .ShadowStack),
   ("separate-loadable-segments",.feature (.Separate .Loadable)),("separate-code",.feature (.Separate .Code)),
   ("noseparate-code",.feature (.Separate .Off)),("report-relative-reloc",.feature .ReportRelative),
   ("nomark-plt",.feature .PlainPlt),("norewrite-endbr",.feature .KeepEndbr),("nounique-symbol",.feature .RepeatedLocals),
   ("nomemory-seal",.feature .Unsealed),("noextern-protected-data",.feature .LocalProtected),
   ("unique",.lone true),("nounique",.lone false),
   ("retpolineplt",.feature .Retpoline),("copyreloc",.ignored false),("force-ibt",.ignored true)]

/-- What the word after `-z` asks for. GNU ld reads the size of the stack as a signed number. -/
inductive Keyword : String → Word → Prop
  | listed {w k} : (w,k) ∈ keywords → Keyword w k
  | page {x n} : numeral x = .ok n → 4096 ≤ n → n ≤ 2^30 → 2^n.log2 = n → Keyword ("max-page-size=" ++ x) (.page n)
  | stack {x n} : numeral x = .ok n → n < 2^63 → Keyword ("stack-size=" ++ x) (.stack n)
  | hidden : Keyword "start-stop-visibility=hidden" (.feature .HiddenMarkers)

/-- All rows of `Switch::parse`. GNU ld has no `copyreloc`. -/
def switches : List (String × Option (bald_args_z_switches.Switch × Bool)) :=
  [("combreloc",some (.CombineRelocs,true)),("nocombreloc",some (.CombineRelocs,false)),
   ("copyreloc",none),("nocopyreloc",some (.CopyRelocs,false)),
   ("now",some (.Now,true)),("lazy",some (.Now,false)),("relro",some (.Relro,true)),("norelro",some (.Relro,false)),
   ("text",some (.PureText,true)),("notext",some (.PureText,false)),("textoff",some (.PureText,false)),
   ("sectionheader",some (.SectionHeaders,true)),("nosectionheader",some (.SectionHeaders,false)),
   ("keep-text-section-prefix",some (.TextSectionPrefix,true)),
   ("nokeep-text-section-prefix",some (.TextSectionPrefix,false)),
   ("pack-relative-relocs",some (.RelativeRelocs,true)),("nopack-relative-relocs",some (.RelativeRelocs,false)),
   ("dynamic-undefined-weak",some (.DynamicUndefinedWeak,true)),
   ("nodynamic-undefined-weak",some (.DynamicUndefinedWeak,false)),
   ("rel",some (.ImplicitAddends,true)),("rela",some (.ImplicitAddends,false)),
   ("start-stop-gc",some (.StartStopGc,true)),("nostart-stop-gc",some (.StartStopGc,false)),
   ("execstack",some (.ExecutableStack,true)),("noexecstack",some (.ExecutableStack,false))]

theorem parse_switch (a : Str) :
    bald_args_z_switches.Switch.parse a false = ok (pick switches a).join := by
  simp only [bald_args_z_switches.Switch.parse,core.str.traits.PartialEqStr.eq,bind_ok,
    switches,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite ok,apply_ite Option.join,Option.join_some,Option.join_none]
  rfl

/-- What a keyword changes in the reference's job. -/
def told : Word → State → State
  | .switch .Now on, s => s.loading ({· with now := on})
  | .switch .Relro on, s => s.output' ({· with relro := on})
  | .switch .CopyRelocs on, s => s.loading ({· with copies := on})
  | .switch .ExecutableStack on, s => s.loading ({· with executableStack := on})
  | .switch .RelativeRelocs on, s => s.link ({· with packRelative := some on})
  | .switch .DynamicUndefinedWeak on, s => s.loading ({· with weakNull := !on})
  | .switch _ _, s => s
  | .defs, s => s.undefined true
  | .undefs, s => s.undefined false
  | .muldefs, s => s.loading ({· with multiple := true})
  | .origin, s => s.loader ({· with origin := true})
  | .noDelete, s => s.loader ({· with noDelete := true})
  | .noOpen, s => s.loader ({· with noOpen := true})
  | .mark bits, s => s.mark bits
  | .feature .Landing, s => s.loading fun l => {l with properties := l.properties ||| 1}
  | .feature .ShadowStack, s => s.loading fun l => {l with properties := l.properties ||| 2}
  | .feature .Retpoline, s => s.loading ({· with retpoline := true})
  | .feature _, s => s
  | .page size, s => s.loading ({· with pageSize := size})
  | .stack size, s => s.loading ({· with stack := size})
  | .lone on, s => if s.job.options.flavor == some .lld then s else s.loading ({· with lone := on})
  | .ignored forced, s =>
    if forced && s.job.options.flavor == some .lld then s.loading fun l => {l with properties := l.properties ||| 1} else s

/-- What the covered `-z` keywords set. Without one for the stack, Bald keeps `none` and asks the inputs. -/
def Switches (z : bald_args_state.ZOptions) (l : LinkReference.Command.Loading) : Prop :=
  z.now = l.now ∧ z.relro = l.output.relro ∧ z.flags.no_copy_reloc = !l.copies ∧
    (z.execstack = some true ↔ l.executableStack = true)

/-- Whether the command names a dynamic linker, whether a long option does, and which. After `--no-dynamic-linker`, Bald's is empty. -/
def Loader (a : bald_args_elf.LayoutArgs (σ := σ)) (named lifted : Bool) (l : LinkReference.Command.Loading) : Prop :=
  a.dynamic_linker_given = l.interpreter.isSome ∧ a.dynamic_linker_long = lifted ∧
    if named then ∀ x, l.interpreter = some x → a.dynamic_linker = x else a.dynamic_linker = ""

/-- How a shared object binds its own names. -/
def Binds (x : bald_args_elf.Bsymbolic) (l : LinkReference.Command.Loading) : Prop :=
  match x with
  | .Off => l.binding = .ordinary
  | .All => l.binding = .all ∧ l.strongOnly = false
  | .Functions => l.binding = .functions ∧ l.strongOnly = false
  | .NonWeak => l.binding = .all ∧ l.strongOnly = true
  | .NonWeakFunctions => l.binding = .functions ∧ l.strongOnly = true

/-- What happens to undefined names in objects and in shared libraries. -/
def Undefined (u : bald_args_unresolved.UnresolvedPolicy) (l : LinkReference.Command.Loading) : Prop :=
  (match u.objects with
    | .Inherit => l.noUndefined = false ∧ l.missing.ignore = false
    | .Ignore => l.noUndefined = false ∧ l.missing.ignore = true
    | .Defs | .Report | .ReportWithDefs => l.noUndefined = true ∧ l.missing.ignore = false) ∧
  l.openLibraries = match u.libraries with
    | .Inherit => none
    | .Report => some false
    | .Ignore => some true

theorem defined {u : bald_args_unresolved.UnresolvedPolicy} {l : LinkReference.Command.Loading} (h : Undefined u l) :
    ∃ v, bald_args_unresolved.UnresolvedPolicy.set_defs u = ok v ∧
      Undefined v {{l with missing := {l.missing with ignore := false}} with noUndefined := true} := by
  obtain ⟨o,p⟩ := u
  cases o <;> exact ⟨_,rfl,⟨rfl,rfl⟩,h.2⟩

/-- Which common symbols make a member of an archive take part. -/
def commons : LinkResolve.ArchiveMode → Option Bool
  | .gnu => none
  | .fortran => some true
  | .lazy => some false

/-- The tags of one kind that name something for the loader. -/
def tagged (l : LinkReference.Command.Loading) (tag : Nat) : List String := (l.tags.filter (·.1 == tag)).map (·.2)

/-- DT_FLAGS_1, as the reference puts it together. -/
def marked (l : LinkReference.Command.Loading) : Nat :=
  l.flags ||| (if l.output.loader.origin then 0x80 else 0) ||| (if l.output.loader.noDelete then 0x8 else 0) |||
    (if l.output.loader.noOpen then 0x40 else 0)

/-- The directory in place of `/`. -/
def Rooted (dir : Option std.path.PathBuf) (root : String) : Prop :=
  match dir with
  | none => root = ""
  | some p => ∃ w, Path p w ∧ root = if w == "/" then "" else w

/-- The ELF number of each target that a covered name selects. x32 shares one with x86-64, so the reference adds a bit. -/
def code : bald_elf_types.Arch → Nat
  | .X86_64 => 62
  | .X32 => 0x1003e
  | .X86 => 3
  | .Aarch64 => 183
  | .Riscv64 => 243
  | .Ppc64 => 21
  | .LoongArch64 => 258
  | .Arm => 40
  | .S390x => 22
  | .M68k => 4
  | .Sh4 => 42
  | .Ppc32 => 20
  | .Sparc64 => 43
  | _ => 0

def style : bald_args_elf.HashStyle → LinkReference.Dynamic.HashStyle
  | .Sysv => .sysv
  | .Gnu => .gnu
  | .Both => .both

/-- Whether `--pack-dyn-relocs` asks for DT_RELR. -/
def relative : bald_args_elf_formats.relocation_packing.PackingFormat → Bool
  | .Relr | .AndroidRelr => true
  | _ => false

/-- What happens to input sections that no linker script places. -/
def placed : bald_args_elf.OrphanHandling → Relr.Dynamic.Script.OrphanPolicy
  | .Place => .place
  | .Warn => .warn
  | .Error => .error
  | .Discard => .discard

def warned : bald_args_unresolved.Severity → Bool
  | .Warning => true
  | .Error => false

/-- The patterns that the reference exports for a request. -/
def exported : bald_args_exports.Export → List String
  | .Pattern x => [x]
  | .Data => []
  | .CppNew => ["_Znw*","_Zna*","_Zdl*","_Zda*"]
  | .CppTypeinfo => ["_ZTI*","_ZTS*"]
  | .List _ | .Versions _ | .Definition _ | .InputFormat _ | .OutputFormat _ => []

/-- The list of names, or the version script, that a request reads. -/
def listing : bald_args_exports.Export → List String
  | .List x => [x.path]
  | _ => []
def versioning : bald_args_exports.Export → List String
  | .Versions x => [x.path]
  | _ => []

/-- The name and the number that a request defines. -/
def defining : bald_args_exports.Export → List (String × Nat)
  | .Definition d => [(d.name,d.value.val)]
  | _ => []

/-- What the later stages of the reference define. -/
def numbers (b : Bald σ) : List (List Nat × Nat) :=
  (b.dynamic.exports.val.flatMap defining).map fun d => (d.1.toUTF8.data.toList.map UInt8.toNat,d.2)

/-- How Bald keeps `-n` and `-N`. -/
def pages : SystemLink.Magic → bald_args_elf.Magic
  | .demand => .Normal
  | .nmagic => .NMagic
  | .omagic => .OMagic

/-- What no covered word changes, or only together with another setting. `build_elf_args` depends on it. Without `-r`, `-n` and `-N` decide
how sections share pages. -/
def Settled (b : Bald σ) (m : SystemLink.Magic) : Prop :=
  (partly b.common.mode = false → b.layout.args.magic = pages m) ∧ b.layout.args.control.section_order.val = [] ∧ b.link.z.flags.execstack_if_needed = false ∧
  b.link.unresolved_diagnostics.keep_output = b.common.args.no_warnings ∧
  (b.dynamic.args.dynamic_data = true → b.dynamic.args.dynamic_list_symbolic = true) ∧
  b.dynamic.args.defsyms.val = [] ∧ b.dynamic.args.defsym_aliases.val = []

/-- What the command asks to be told about, and what it does not accept. Bald counts `--trace` in one byte. -/
def Reported (b : Bald σ) (r : Reports) : Prop :=
  b.common.args.trace.val = min r.trace 255 ∧ b.link.args.gc_report = (if r.collected then .DefaultStream else .Disabled) ∧
  b.optimization.args.print_memory_usage = r.memory ∧ b.link.reports.cross_reference.getD false = r.cross ∧
  b.link.reports.stack_error.getD false = r.stackError ∧ b.link.reports.stack.getD true = r.stackWarning ∧
  b.link.reports.writable_code_error.getD false = r.codeError ∧ b.link.reports.writable_code.getD true = r.codeWarning

/-- The addresses that `-Ttext`, `-Tdata` and `-Tbss` give. In the reference, the last one stands first. -/
def Placed (b : Bald σ) (starts : List (String × Nat)) : Prop :=
  ∃ text data bss : Option Std.U64, b.layout.args.control.short_segment_starts.val = [text,data,bss] ∧
    starts.lookup ".text" = text.map (·.val) ∧ starts.lookup ".data" = data.map (·.val) ∧ starts.lookup ".bss" = bss.map (·.val) ∧
    ∀ s ∈ starts, s.1 ∈ [".text",".data",".bss"]

/-- What `--sort-section` sorts by. The other orders are not GNU ld's. -/
def sorted : bald_args_elf.SectionOrder → Option SystemLink.SortKey
  | .SortByName => some .name
  | .SortByAlignment => some .alignment
  | _ => none

/-- The settings that need no more than a value on each side. -/
structure More (s : State) (b : Bald σ) : Prop where
  flavor : s.job.options.flavor = some .gnu
  exports : s.job.loading.exportDynamic = b.link.args.export_dynamic
  tags : s.job.loading.output.newDtags = !b.dynamic.args.legacy_rpath
  binds : Binds b.dynamic.args.bsymbolic s.job.loading
  unique : s.job.loading.unique = b.link.args.gnu_unique
  strict : s.job.loading.strictVersions = b.dynamic.args.no_undefined_version
  undefined : Undefined b.link.z.unresolved s.job.loading
  multiple : b.link.z.multiple_definitions = if s.job.loading.multiple then .Allow else .Reject
  commons : b.link.args.fortran_common = commons s.job.options.archiveMode
  packs : b.link.z.pack_relative_relocs = (s.job.packRelative == some true)
  marks : b.link.z.flags.dt_flags_1.val = marked s.job.loading
  origin : b.link.z.flags.dt_flags.val = if s.job.loading.output.loader.origin then 1 else 0
  relax : b.optimization.args.relax = s.job.relaxation.relax.getD true
  machine : s.job.machine = b.optimization.args.emulation.map code
  root : Rooted b.link.args.sysroot s.job.sysroot
  paths : s.job.loading.rpaths = b.common.args.rpath.val
  init : s.job.loading.init = b.common.args.init.getD "_init"
  fini : s.job.loading.fini = b.link.args.fini.getD "_fini"
  audit : tagged s.job.loading 0x6ffffefc = b.dynamic.args.audit.val
  depaudit : tagged s.job.loading 0x6ffffefb = b.dynamic.args.depaudit.val
  filter : tagged s.job.loading 0x7fffffff = b.dynamic.args.filter.val
  auxiliary : tagged s.job.loading 0x7ffffffd = b.dynamic.args.auxiliary.val
  overlooked : s.job.loading.missing.names.reverse = b.link.args.ignore_unresolved.val
  required : s.job.loading.required = b.dynamic.args.require_defined.val
  hash : s.job.loading.output.hashStyle = style b.layout.args.hash_style
  packed : s.job.loading.output.packRelative = relative b.link.z.packing_format
  orphans : s.job.options.orphanPolicy.getD .place = placed b.link.args.orphan_handling
  sections : s.job.loading.order = sorted b.layout.args.section_order
  soname : s.job.loading.soname = b.common.args.soname
  dependencies : s.job.dependencies = b.common.args.dependency_file.map named
  standard : s.job.systemDirs = !b.common.information.no_standard_libraries
  nearby : s.job.loading.nearby = b.dynamic.args.rpath_link.val
  report : s.job.loading.missing.report = warned b.link.unresolved_diagnostics.severity
  properties : s.job.loading.properties =
    (if b.link.z.flags.cet.ibt then 1 else 0) ||| (if b.link.z.flags.cet.shstk then 2 else 0)
  retpoline : b.link.z.flags.cet.retpoline_plt = s.job.loading.retpoline
  page : s.job.loading.pageSize = (b.link.z.max_page_size.map UScalar.val).getD 4096
  stack : s.job.loading.stack = (b.link.z.flags.stack_size.map UScalar.val).getD 0
  base : s.job.loading.base = b.common.args.image_base.map UScalar.val
  quiet : s.job.loading.missing.quiet = b.common.args.no_warnings
  /-- Without warnings, it does not matter whether they are fatal. -/
  fatal : s.job.loading.missing.quiet = false → s.job.loading.missing.fatal = b.common.args.fatal_warnings
  shown : s.job.loading.exports = b.dynamic.exports.val.flatMap exported
  listed : (s.job.loading.listed || s.job.loading.lists.any (·.2)) = b.dynamic.args.dynamic_list_symbolic
  lists : s.job.loading.lists.map (·.1) = b.dynamic.exports.val.flatMap listing
  versions : s.job.loading.versionScript.toList = b.dynamic.exports.val.flatMap versioning
  definitions : s.job.loading.definitions = (b.dynamic.exports.val.flatMap defining).map fun d => ⟨d.1,none,d.2⟩
  assigned : (s.job.options.definitions.map fun a => (a.name.bytes,a.value)) = numbers b
  data : s.job.loading.exportData = b.dynamic.args.dynamic_data
  leading : b.layout.static_mode = s.leading
  left : s.shared = shared b.common.mode
  weak : s.job.loading.weakNull = (b.link.z.flags.symbols.dynamic_undefined_weak == some false)
  visible : s.job.loading.keepExported = b.link.args.gc_keep_exported
  /-- The reference looks for these words. Bald keeps the answer. -/
  stacked : b.link.z.execstack.isSome = true → s.job.stacked = true
  lone : b.link.z.flags.gnu_flags_1.val = if s.job.loading.lone then 1 else 0
  /-- What Bald's options leave open has the value that the reference starts with. -/
  reports : Reported b s.job.reports
  traced : s.job.traced = b.link.reports.traced.val
  starts : Placed b s.job.loading.starts
  settled : Settled b s.job.loading.magic

/-- The same facts about other states with equal settings. -/
macro "kept% " h:ident : term => `(More.mk ($h).flavor ($h).exports ($h).tags ($h).binds ($h).unique ($h).strict ($h).undefined ($h).multiple ($h).commons ($h).packs ($h).marks ($h).origin ($h).relax ($h).machine ($h).root ($h).paths ($h).init ($h).fini ($h).audit ($h).depaudit ($h).filter ($h).auxiliary ($h).overlooked ($h).required ($h).hash ($h).packed ($h).orphans ($h).sections ($h).soname ($h).dependencies ($h).standard ($h).nearby ($h).report ($h).properties ($h).retpoline ($h).page ($h).stack ($h).base ($h).quiet ($h).fatal ($h).shown ($h).listed ($h).lists ($h).versions ($h).definitions ($h).assigned ($h).data ($h).leading ($h).left ($h).weak ($h).visible ($h).stacked ($h).lone ($h).reports ($h).traced ($h).starts ($h).settled)

/-- They also hold if only -static changes something. -/
macro "aged% " h:ident l:term:max : term => `(More.mk ($h).flavor ($h).exports ($h).tags ($h).binds ($h).unique ($h).strict ($h).undefined ($h).multiple ($h).commons ($h).packs ($h).marks ($h).origin ($h).relax ($h).machine ($h).root ($h).paths ($h).init ($h).fini ($h).audit ($h).depaudit ($h).filter ($h).auxiliary ($h).overlooked ($h).required ($h).hash ($h).packed ($h).orphans ($h).sections ($h).soname ($h).dependencies ($h).standard ($h).nearby ($h).report ($h).properties ($h).retpoline ($h).page ($h).stack ($h).base ($h).quiet ($h).fatal ($h).shown ($h).listed ($h).lists ($h).versions ($h).definitions ($h).assigned ($h).data $l ($h).left ($h).weak ($h).visible ($h).stacked ($h).lone ($h).reports ($h).traced ($h).starts ($h).settled)

/-- They also hold for another kind of output, if both programs remember -shared, and only -r changes how pages are used. -/
macro "turned% " h:ident l:term:max m:term:max : term => `(More.mk ($h).flavor ($h).exports ($h).tags ($h).binds ($h).unique ($h).strict ($h).undefined ($h).multiple ($h).commons ($h).packs ($h).marks ($h).origin ($h).relax ($h).machine ($h).root ($h).paths ($h).init ($h).fini ($h).audit ($h).depaudit ($h).filter ($h).auxiliary ($h).overlooked ($h).required ($h).hash ($h).packed ($h).orphans ($h).sections ($h).soname ($h).dependencies ($h).standard ($h).nearby ($h).report ($h).properties ($h).retpoline ($h).page ($h).stack ($h).base ($h).quiet ($h).fatal ($h).shown ($h).listed ($h).lists ($h).versions ($h).definitions ($h).assigned ($h).data ($h).leading $l ($h).weak ($h).visible ($h).stacked ($h).lone ($h).reports ($h).traced ($h).starts ⟨$m,($h).settled.2⟩)

/-- Bald and the reference agree after the same words, for the driver that
follows GNU ld. -/
structure Carries (s : State) (b : Bald σ) : Prop where
  inputs : Inputs s b.input b.stack
  elf : b.macho.ld64_syntax = false ∧ b.macho.output_option = none ∧ ∀ m, b.link.z.packing_format ≠ .Invalid m
  kind : ∃ g, b.common.mode = .Gnu g ∧ Kinds s.job.kind g
  output : Path b.common.args.output s.job.output
  entry : Start b.common.args.entry s.job
  dirs : List.Forall₂ Path b.input.lib_dirs.val s.job.dirs
  forced : List.Forall₂ Symbol b.dynamic.args.undefined.val s.job.options.forced
  gc : b.layout.args.gc_sections = s.job.gc
  header : b.layout.args.eh_frame_hdr = s.job.frameHeader
  finish : s.job.finish = finishing b
  switches : Switches b.link.z s.job.loading
  loader : Loader b.layout.args s.dynamicLinker s.lifted s.job.loading
  more : More s b

/-- After an option only the settings that it can change need a proof. -/
macro "carried% " h:ident s:term:max m:term:max : term => `(Carries.mk
  ⟨($h).inputs.argv,($h).inputs.settings,($h).inputs.plain,($h).inputs.saved,($h).inputs.coff,($h).inputs.lib,
    ($h).inputs.matched,($h).inputs.depth,($h).inputs.items⟩
  ⟨($h).elf.1,($h).elf.2.1,($h).elf.2.2⟩ ($h).kind ($h).output ($h).entry ($h).dirs ($h).forced ($h).gc ($h).header ($h).finish
  $s ($h).loader $m)

/-- Leave the settings that `m` does not show. -/
macro "more " m:ident : tactic => `(tactic| (constructor <;> try first
  | exact ($m).flavor | exact ($m).exports | exact ($m).tags | exact ($m).binds | exact ($m).unique | exact ($m).strict
  | exact ($m).undefined | exact ($m).multiple | exact ($m).commons | exact ($m).packs | exact ($m).marks | exact ($m).origin
  | exact ($m).relax | exact ($m).machine | exact ($m).root | exact ($m).paths | exact ($m).init | exact ($m).fini | exact ($m).audit | exact ($m).depaudit
  | exact ($m).filter | exact ($m).auxiliary | exact ($m).overlooked | exact ($m).required | exact ($m).hash | exact ($m).packed | exact ($m).orphans | exact ($m).sections | exact ($m).soname | exact ($m).dependencies | exact ($m).standard | exact ($m).nearby | exact ($m).report | exact ($m).properties | exact ($m).retpoline | exact ($m).page | exact ($m).stack | exact ($m).base | exact ($m).quiet | exact ($m).fatal | exact ($m).shown | exact ($m).listed | exact ($m).lists | exact ($m).versions | exact ($m).definitions | exact ($m).assigned | exact ($m).data | exact ($m).leading | exact ($m).left | exact ($m).weak | exact ($m).visible | exact ($m).stacked | exact ($m).lone | exact ($m).reports | exact ($m).traced | exact ($m).starts | exact ($m).settled))

/-- The lengths of Bald's lists of names, and of its options for some targets. -/
def lengths (b : Bald σ) : List Nat :=
  [b.common.args.rpath.val.length,b.dynamic.args.rpath_link.val.length,b.dynamic.args.audit.val.length,
   b.dynamic.args.depaudit.val.length,b.dynamic.args.filter.val.length,b.dynamic.args.auxiliary.val.length,
   b.link.args.ignore_unresolved.val.length,b.dynamic.args.require_defined.val.length,
   b.layout.args.keep_unique.val.length,b.dynamic.args.wrap.val.length,b.link.args.target_options.val.length,
   b.dynamic.exports.val.length,b.link.reports.kept_names.val.length,b.link.reports.traced.val.length,
   b.link.ignored_z.val.length]

/-- Room for `k` more words, and for `m` more names in lists of archives. -/
structure Spare (b : Bald σ) (k m : Nat) : Prop where
  inputs : Room b.input b.stack k
  dirs : b.input.lib_dirs.val.length + k ≤ U32.max
  forced : b.dynamic.args.undefined.val.length + k ≤ U32.max
  plugins : b.link.args.plugins.val.length + k ≤ U32.max ∧ b.link.args.plugin_opts.val.length + k ≤ U32.max
  names : (∀ n ∈ lengths b, n + k ≤ U32.max) ∧ b.dynamic.args.exclude_libs.val.length + m ≤ Usize.max

theorem Spare.less {b : Bald σ} {k n m : Nat} (h : Spare b k m) (le : n ≤ k) : Spare b n m := by
  refine ⟨⟨?_,?_,?_,fun d gnu => ?_⟩,?_,?_,?_,fun m l => ?_,h.names.2⟩
  · have := h.inputs.inputs; omega
  · have := h.inputs.stack; omega
  · have := h.inputs.ordinal; omega
  · have := h.inputs.depth d gnu; omega
  · have := h.dirs; omega
  · have := h.forced; omega
  · have := h.plugins; omega
  · have := h.names.1 m l; omega

theorem Spare.fewer {b : Bald σ} {k n m : Nat} (h : Spare b k m) (le : n ≤ m) : Spare b k n :=
  ⟨h.inputs,h.dirs,h.forced,h.plugins,h.names.1,by have := h.names.2; omega⟩

inductive Section | collect (on : Bool) | index (on : Bool) | identity (on : Bool)

/-- The options that keep or drop unused sections, and that add an index of
the unwind records or a build ID. -/
def sections : List (String × Section) :=
  [("--gc-sections",.collect true),("--no-gc-sections",.collect false),
   ("--eh-frame-hdr",.index true),("--no-eh-frame-hdr",.index false),
   ("--build-id",.identity true),("--no-build-id",.identity false)]

inductive Removal | all | debug | locals | temporaries | nothing

/-- The options that leave out debug sections or symbols. -/
def removals : List (String × Removal) :=
  [("-s",.all),("--strip-all",.all),("-S",.debug),("--strip-debug",.debug),
   ("-X",.temporaries),("--discard-locals",.temporaries),("-discard-locals",.temporaries),("--discard-none",.nothing),
   ("-x",.locals),("--discard-all",.locals),("-discard-all",.locals)]

/-- What the reference does for the options in `modes`, apart from the last. -/
def chosen : bald_args_spelling.link_mode.LinkMode → State → LinkObjects.ResultOf State
  | .Static, s | .Archive, s => pure {s with flags.static := true, leading := s.leading || s.fresh}
  | .Dynamic, s => pure {s with flags.static := false}
  | .Pie, s => s.choose .pie
  | .Executable, s => s.choose .executable
  | .Shared _, s => s.choose .shared
  | .Relocatable _, s => s.partly

/-- What an option does with the word after it. -/
inductive Want | output | entry | directory | library | forced | loader | shortLoader

def operands : List (String × Want) :=
  [("-u",.forced),("--undefined",.forced),("-dynamic-linker",.loader),("--dynamic-linker",.loader),("-I",.shortLoader),
   ("-o",.output),("--output",.output),("-e",.entry),("--entry",.entry),
   ("-L",.directory),("--library-path",.directory),("-l",.library),("--library",.library)]

/-- What the reference does for them. -/
def wanted : Want → State → String → LinkObjects.ResultOf State
  | .output, s, x => pure (s.link ({· with output := x}))
  | .entry, s, x => do
    let start ← symbol x
    return (s.options ({· with start})).link ({· with explicitEntry := true})
  | .directory, s, x => pure (s.link fun j => {j with dirs := j.dirs ++ [x]})
  | .library, s, x => pure (s.add ("-l" ++ x))
  | .forced, s, x => do
    let n ← symbol x
    return s.options fun o => {o with forced := o.forced ++ [n]}
  | .loader, s, x => pure {s.loading ({· with interpreter := some x}) with dynamicLinker := true, lifted := true}
  | .shortLoader, s, x => pure {s.loading ({· with interpreter := some x}) with dynamicLinker := true}

theorem then_ok {α β : Type} {x : LinkObjects.ResultOf α} {f : α → LinkObjects.ResultOf β} {t : β}
    (h : x >>= f = .ok t) : ∃ y, x = .ok y ∧ f y = .ok t := by
  cases x with
  | error m => cases h
  | ok y => exact ⟨y,rfl,h⟩

#print axioms parse_switch
end CommandOptions
