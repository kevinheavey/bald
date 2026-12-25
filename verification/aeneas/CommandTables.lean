import CommandWords

/-! The options without a value that choose one setting, and those whose value is a name that the link
keeps: each table has the words that Bald's `parse` knows. -/
open Aeneas Aeneas.Std Result
open bald_args CommandWords
open bald_args_tables.settings (Setting)
open bald_args_tables.named (Named)
open bald_args_tables (choice.folding choice.compression)
open bald_args_tables.choice (Choice)
open bald_args_z_words.feature (Feature)
open bald_args_tables.request (Request)
open bald_args_tables.hint (Hint)
namespace CommandTables

/-- The options of `Setting::parse`. -/
def settings : List (String × Setting) :=
  [("-E",.ExportDynamic true),("--export-dynamic",.ExportDynamic true),("-export-dynamic",.ExportDynamic true),
   ("--no-export-dynamic",.ExportDynamic false),("--enable-new-dtags",.RunPath true),
   ("--disable-new-dtags",.RunPath false),("-Bno-symbolic",.Symbolic .Off),("-Bsymbolic",.Symbolic .All),
   ("-Bsymbolic-functions",.Symbolic .Functions),("--Bsymbolic-non-weak",.Symbolic .NonWeak),
   ("-Bsymbolic-non-weak",.Symbolic .NonWeak),("--Bsymbolic-non-weak-functions",.Symbolic .NonWeakFunctions),
   ("-Bsymbolic-non-weak-functions",.Symbolic .NonWeakFunctions),("--gnu-unique",.UniqueSymbols true),
   ("--no-gnu-unique",.UniqueSymbols false),("--no-undefined-version",.StrictVersions true),
   ("--undefined-version",.StrictVersions false),("--allow-shlib-undefined",.OpenLibraries true),
   ("--no-allow-shlib-undefined",.OpenLibraries false),("--no-undefined",.Defined),("-no-undefined",.Defined),
   ("--allow-multiple-definition",.MultipleDefinitions true),
   ("--no-allow-multiple-definition",.MultipleDefinitions false),("--fortran-common",.ArchiveCommons true),
   ("--no-fortran-common",.ArchiveCommons false),("--relax",.Relax true),("--no-relax",.Relax false),
   ("-q",.EmitRelocs),("--emit-relocs",.EmitRelocs),("--no-icf",.NoFolding),
   ("--print-icf-sections",.ReportFolds true),("--no-print-icf-sections",.ReportFolds false),
   ("--no-dynamic-linker",.NoDynamicLinker),("-Bgroup",.Group),("--warn-unresolved-symbols",.WarnUndefined true),
   ("--error-unresolved-symbols",.WarnUndefined false),("-M",.PrintMap),("--print-map",.PrintMap),
   ("-nostdlib",.NoStandardLibraries),("--secure-plt",.SecurePlt)]

theorem parse_setting (a : Str) : Setting.parse a = ok (pick settings a) := by
  simp only [Setting.parse,core.str.traits.PartialEqStr.eq,bind_ok,
    settings,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite ok]

/-- The options of `Hint::parse`. The reference ignores them, except those that `CommandRequests.hinted` lists. -/
def hints : List (String × Hint) :=
  [("-Qy",.Nothing),("-flto",.Nothing),("--no-android-memtag-note",.Nothing),
   ("--accept-unknown-input-arch",.Nothing),("--no-accept-unknown-input-arch",.Nothing),
   ("--check-uleb128",.Nothing),("--no-check-uleb128",.Nothing),("--ctf-variables",.Nothing),
   ("--no-ctf-variables",.Nothing),("--ctors-in-init-array",.Nothing),("--detach",.Nothing),
   ("--no-detach",.Nothing),("--disable-linker-version",.Nothing),("--disable-multiple-abs-defs",.Nothing),
   ("--keep-files-mapped",.Nothing),("--no-keep-files-mapped",.Nothing),("--keep-memory",.Nothing),
   ("--no-keep-memory",.Nothing),("--map-whole-files",.Nothing),("--no-map-whole-files",.Nothing),
   ("--mmap-output-file",.Nothing),("--no-mmap-output-file",.Nothing),("--no-detect-odr-violations",.Nothing),
   ("--no-enum-size-warning",.Nothing),("--no-wchar-size-warning",.Nothing),("--no-print-map-discarded",.Nothing),
   ("--no-print-map-locals",.Nothing),("--posix-fallocate",.Nothing),("--no-posix-fallocate",.Nothing),
   ("--preread-archive-symbols",.Nothing),("--reduce-memory-overheads",.Nothing),("--strip-discarded",.Nothing),
   ("--no-strip-discarded",.Nothing),("--strip-lto-sections",.Nothing),("--text-reorder",.Nothing),
   ("--no-text-reorder",.Nothing),("--vs-diagnostics",.Nothing),("--warn-alternate-em",.Nothing),
   ("--warn-constructors",.Nothing),("--no-warn-constructors",.Nothing),("--warn-drop-version",.Nothing),
   ("--no-warn-drop-version",.Nothing),("--warn-ifunc-textrel",.Nothing),("--no-warn-ifunc-textrel",.Nothing),
   ("--warn-multiple-gp",.Nothing),("--warn-once",.Nothing),("--warn-search-mismatch",.Nothing),
   ("--xosegment",.Nothing),("--no-xosegment",.Nothing),("--no-copy-dt-needed-entries",.OwnLibraries),
   ("--no-add-needed",.OwnLibraries),("--no-dependent-libraries",.NamedLibraries),("--verbose",.Verbose),
   ("--no-print-gc-sections",.HideCollected),("--quick-exit",.QuickExit true),("--no-quick-exit",.QuickExit false),
   ("--fork",.Fork),("--no-warn-mismatch",.MixMachines),("--check-sections",.CheckSections true),
   ("--no-check-sections",.CheckSections false),("--no-call-graph-profile-sort",.KeepOrder),("-EL",.LittleEndian),
   ("--no-execute-only",.ReadableCode),("--warn-symbol-ordering",.WarnOrder true),
   ("--no-warn-symbol-ordering",.WarnOrder false),("--no-apply-dynamic-relocs",.PlainAddends),
   ("--rosegment",.ReadOnlySegment true),("--no-rosegment",.ReadOnlySegment false),
   ("--ld-generated-unwind-info",.PltUnwindInfo true),("--no-ld-generated-unwind-info",.PltUnwindInfo false),
   ("--fat-lto-objects",.FatObjects true),("--no-fat-lto-objects",.FatObjects false),
   ("--ignore-function-address-equality",.SharedFunctions),("--ignore-data-address-equality",.SharedData),
   ("--warn-common",.WarnCommon true),("--no-warn-common",.WarnCommon false),("--warn-execstack",.WarnStack),
   ("--warn-execstack-objects",.WarnStackObjects),("--no-warn-execstack",.AllowStack),
   ("--no-error-execstack",.StackIsNoError),("--warn-rwx-segments",.WarnWritableCode true),
   ("--no-warn-rwx-segments",.WarnWritableCode false),("--no-error-rwx-segments",.WritableCodeIsNoError),
   ("--gdb-index",.IndexForGdb true),("--no-gdb-index",.IndexForGdb false),("--debug-names",.IndexNames true),
   ("--no-debug-names",.IndexNames false),("--no-warn-search-mismatch",.HideSkippedLibraries),
   ("--cref",.CrossReference true),("--no-cref",.CrossReference false),("--warn-textrel",.WarnTextRelocations true true),
   ("--warn-shared-textrel",.WarnTextRelocations true false),("--no-warn-textrel",.WarnTextRelocations false false),
   ("--no-warn-shared-textrel",.WarnTextRelocations false false),("--warn-backrefs",.WarnBackwardReferences true),
   ("--no-warn-backrefs",.WarnBackwardReferences false),("--demangle",.MangledNames false),("--no-demangle",.MangledNames true),
   ("--traditional-format",.TraditionalFormat),("--warn-section-align",.WarnSectionAlign),
   ("--verbose-bp-section-orderer",.VerboseOrder),("--no-bp-compression-sort-startup-functions",.PlainStartup),
   ("--no-threads",.OneThread),("--no-color-diagnostics",.PlainMessages),("--force-exe-suffix",.ExeSuffix),
   ("-g",.Nothing),("-v",.ShowVersion),("--stats",.Statistics),("-t",.ListInputs),("--trace",.ListInputs),
   ("--print-gc-sections",.ListCollected),("--print-memory-usage",.ListMemory),("--sort-common",.LargeCommonsFirst),("--sort_common",.LargeCommonsFirst),
   ("--incremental",.Incremental true),("--no-incremental",.Incremental false)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem parse_hint (a : Str) : Hint.parse a = ok (pick hints a) := by
  simp only [Hint.parse,core.str.traits.PartialEqStr.eq,bind_ok,
    hints,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite ok]

/-- The options of `Request::parse` that ask for something. -/
def demands : List (String × Request) :=
  [("-w",.Quiet),("--no-warnings",.Quiet),("--fatal-warnings",.FatalWarnings true),("--no-fatal-warnings",.FatalWarnings false),
   ("--dynamic-list-data",.ListData),("--dynamic-list-cpp-new",.ListCppNew),("--dynamic-list-cpp-typeinfo",.ListCppTypeinfo),
   ("--gc-keep-exported",.KeepExported),("-n",.Pages false true),("--nmagic",.Pages false true),("-N",.Pages true true),
   ("--omagic",.Pages true true),("--no-nmagic",.Pages false false),("--no-omagic",.Pages true false),("--package-metadata",.NoPackage),
   ("--error-execstack",.StackIsError),("--error-rwx-segments",.WritableCodeIsError),
   ("--copy-dt-needed-entries",.AllLibraries),("--add-needed",.AllLibraries)]

/-- The options of `Request::parse`. -/
def requests : List (String × Request) := demands ++ hints.map fun r => (r.1,.Hint r.2)

theorem pick_append {α : Type} (xs ys : List (String × α)) (a : Str) : pick (xs ++ ys) a = (pick xs a).or (pick ys a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,pick,ih]
    split <;> rfl

theorem pick_map {α β : Type} (f : α → β) (xs : List (String × α)) (a : Str) :
    pick (xs.map fun r => (r.1,f r.2)) a = (pick xs a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,pick,ih]
    split <;> rfl

theorem ite_or {α : Type} {c : Prop} [Decidable c] (x y z : Option α) : (if c then x else y).or z = if c then x.or z else y.or z := by
  split <;> rfl

theorem ite_then {α β : Type} {c : Prop} [Decidable c] (x y : Result α) (f : α → Result β) :
    Std.bind (if c then x else y) f = if c then Std.bind x f else Std.bind y f := by
  split <;> rfl

theorem ite_pull {α β : Type} {c : Prop} [Decidable c] (x y : Option α) (f : α → Option β) :
    (if c then x else y).bind f = if c then x.bind f else y.bind f := by
  split <;> rfl

theorem parse_request (a : Str) : Request.parse a = ok (pick requests a) := by
  rw [requests,pick_append,pick_map]
  simp only [Request.parse,core.str.traits.PartialEqStr.eq,bind_ok,parse_hint,
    demands,pick,decide_eq_true_eq,toStr_str]
  cases pick hints a <;> simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,Option.map_none,Option.map_some,
    ite_or,Option.some_or,Option.none_or,apply_ite ok]

/-- The options of `request::valued`. -/
def askers : List String :=
  ["--version-script","--dynamic-list","--export-dynamic-symbol-list","--export-dynamic-symbol","--exclude-libs",
   "--format","--oformat","--defsym","--gpsize","--max-cache-size","--hash-size","--flto-partition"]

/-- The options of `Named::parse`. -/
def names : List (String × Named) :=
  [("-rpath",.RunPath),("--rpath",.RunPath),("-rpath-link",.LinkPath),("--rpath-link",.LinkPath),
   ("-init",.Initializer),("--init",.Initializer),("-fini",.Finalizer),("--fini",.Finalizer),
   ("--audit",.Audit),("-P",.DependencyAudit),("--depaudit",.DependencyAudit),("--filter",.Filter),
   ("-f",.Auxiliary),("--auxiliary",.Auxiliary),("--sysroot",.SystemRoot),
   ("--ignore-unresolved-symbol",.Overlooked),("--require-defined",.Required),("--keep-unique",.Unfolded),
   ("--wrap",.Wrapped),("-soname",.SharedName),("--soname",.SharedName),("-h",.SharedName),
   ("--dependency-file",.Dependencies),("-Map",.Map),("--Map",.Map),
   ("-y",.Traced),("--trace-symbol",.Traced),("-A",.Architecture),("--architecture",.Architecture)]

theorem parse_named (a : Str) : Named.parse a = ok (pick names a) := by
  simp only [Named.parse,core.str.traits.PartialEqStr.eq,bind_ok,
    names,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite ok]

/-- The names after `-m` that `machine::set` knows, with their targets, and whether they are for programs
without an operating system. -/
def targets : List (String × bald_elf_types.Arch × Bool) :=
  [("elf_x86_64",.X86_64,false),("elf32_x86_64",.X32,false),("elf_i386",.X86,false),("aarch64linux",.Aarch64,false),
   ("aarch64elf",.Aarch64,true),("elf64lriscv",.Riscv64,false),("elf64lppc",.Ppc64,false),
   ("elf64loongarch",.LoongArch64,false),("armelf_linux_eabi",.Arm,false),("elf64_s390",.S390x,false),
   ("m68kelf",.M68k,false),("shlelf_linux",.Sh4,false),("shlelf",.Sh4,false),("elf32ppclinux",.Ppc32,false),
   ("elf32ppc",.Ppc32,false),("elf64_sparc",.Sparc64,false)]

theorem parse_target (a : Str) : bald_args_tables.machine.target a = ok (pick targets a) := by
  simp only [bald_args_tables.machine.target,core.str.traits.PartialEqStr.eq,bind_ok,
    targets,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite ok]

/-- The words after `-z` that `Feature::parse` knows. -/
def features : List (String × Feature) :=
  [("ibt",.Landing),("ibtplt",.LandingPlt),("shstk",.ShadowStack),("separate-loadable-segments",.Separate .Loadable),
   ("separate-code",.Separate .Code),("noseparate-code",.Separate .Off),("report-relative-reloc",.ReportRelative),
   ("nomark-plt",.PlainPlt),("retpolineplt",.Retpoline),("norewrite-endbr",.KeepEndbr),("nounique-symbol",.RepeatedLocals),
   ("nomemory-seal",.Unsealed),("noextern-protected-data",.LocalProtected),("start-stop-visibility=hidden",.HiddenMarkers)]

theorem parse_feature (a : Str) : Feature.parse a = ok (pick features a) := by
  simp only [Feature.parse,core.str.traits.PartialEqStr.eq,bind_ok,
    features,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite ok]

/-- The long names of `step` that can have their value after `=`. -/
def joining : List String :=
  ["--output","--library","--library-path","--entry","--dynamic-linker","-dynamic-linker","--undefined","--rpath","-rpath",
   "--rpath-link","-rpath-link","--init","-init","--fini","-fini","--audit","--depaudit",
   "--filter","--auxiliary","--sysroot","--ignore-unresolved-symbol","--require-defined",
   "--keep-unique","--wrap","--soname","-soname","--dependency-file","--trace-symbol","--architecture","-Map","--Map"]

/-- The letters of `step` that can have their value in the same word. -/
def letters : List String := ["-L","-l","-e","-u","-y","-P","-I","-o","-h","-f","-A"]

/-- All letters that can, with those that stand for a long name. -/
def glueing : List String := letters ++ ["-z","-F","-R","-b","-G"]

def attached : List String := joining ++ letters

theorem attached_eq (a : Str) : bald_args_plain.words.attached a = ok (pick (attached.map (·,())) a).isSome := by
  simp only [bald_args_plain.words.attached,core.str.traits.PartialEqStr.eq,bind_ok,
    attached,joining,letters,List.cons_append,List.nil_append,List.map_cons,List.map_nil,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite Option.isSome,apply_ite ok,Option.isSome_some,Option.isSome_none]

/-- The long names that `double` finds behind one dash, for each of its tables. -/
def firstSingles : List String :=
  ["accept-unknown-input-arch","add-needed","allow-multiple-definition","allow-shlib-undefined","as-needed","build-id",
   "check-sections","check-uleb128","copy-dt-needed-entries","cref","ctf-variables","ctors-in-init-array","debug-names",
   "demangle","detach","disable-linker-version","disable-multiple-abs-defs","disable-new-dtags","discard-none",
   "dynamic-list-cpp-new","dynamic-list-cpp-typeinfo","dynamic-list-data","eh-frame-hdr","emit-relocs","enable-new-dtags",
   "end-group","end-lib","error-execstack","error-rwx-segments","error-unresolved-symbols","fat-lto-objects",
   "fatal-warnings","force-exe-suffix","fork","fortran-common","gc-keep-exported","gc-sections","gdb-index","gnu-unique",
   "ignore-data-address-equality","ignore-function-address-equality","keep-files-mapped","keep-memory",
   "mmap-output-file"]

def negativeSingles : List String :=
  ["no-accept-unknown-input-arch","no-add-needed","no-allow-multiple-definition","no-allow-shlib-undefined",
   "no-android-memtag-note","no-apply-dynamic-relocs","no-as-needed","no-bp-compression-sort-startup-functions",
   "no-build-id","no-call-graph-profile-sort","no-check-sections","no-check-uleb128","no-color-diagnostics",
   "no-copy-dt-needed-entries","no-cref","no-ctf-variables","no-debug-names","no-demangle","no-dependent-libraries",
   "no-detach","no-detect-odr-violations","no-dynamic-linker","no-eh-frame-hdr","no-enum-size-warning","no-error-execstack",
   "no-error-rwx-segments","no-execute-only","no-export-dynamic","no-fat-lto-objects","no-fatal-warnings",
   "no-fortran-common","no-gc-sections","no-gdb-index","no-gnu-unique","no-icf","no-incremental","no-keep-files-mapped",
   "no-keep-memory","no-ld-generated-unwind-info","no-map-whole-files","no-mmap-output-file","no-nmagic",
   "no-posix-fallocate","no-print-gc-sections","no-print-icf-sections","no-print-map-discarded","no-print-map-locals",
   "no-quick-exit","no-relax","no-rosegment","no-strip-discarded","no-text-reorder","no-threads","no-undefined-version",
   "no-warn-backrefs","no-warn-common","no-warn-constructors","no-warn-drop-version","no-warn-execstack",
   "no-warn-ifunc-textrel","no-warn-mismatch","no-warn-rwx-segments","no-warn-search-mismatch","no-warn-shared-textrel",
   "no-warn-symbol-ordering","no-warn-textrel","no-warnings","no-wchar-size-warning","no-whole-archive","no-xosegment"]

def lastSingles : List String :=
  ["package-metadata","pic-executable","pop-state","posix-fallocate","preread-archive-symbols","print-gc-sections",
   "print-icf-sections","print-map","print-memory-usage","push-state","quick-exit","reduce-memory-overheads","relax",
   "relocatable","rosegment","secure-plt","sort-common","sort_common","start-group","start-lib","stats","strip-all","strip-debug",
   "strip-discarded","strip-lto-sections","text-reorder","trace","traditional-format","verbose","verbose-bp-section-orderer",
   "vs-diagnostics","warn-alternate-em","warn-backrefs","warn-common","warn-constructors","warn-drop-version",
   "warn-execstack","warn-execstack-objects","warn-ifunc-textrel","warn-multiple-gp","warn-once","warn-rwx-segments",
   "warn-search-mismatch","warn-section-align","warn-shared-textrel","warn-symbol-ordering","warn-textrel",
   "warn-unresolved-symbols","whole-archive","xosegment"]

def valuedSingles : List String :=
  ["audit","auxiliary","compress-debug-sections","defsym","depaudit","dependency-file","dynamic-list","entry","exclude-libs",
   "filter","flto-partition","gpsize","hash-size","hash-style","icf","ignore-unresolved-symbol","image-base","keep-unique",
   "orphan-handling","pack-dyn-relocs","require-defined","sort-section","sysroot","trace-symbol","undefined",
   "unresolved-symbols","version-script","wrap"]

def singles : List String := firstSingles ++ negativeSingles ++ lastSingles ++ valuedSingles

/-- Each name with one dash, and with two. -/
def twice (names : List String) : List (String × String) := names.map fun n => ("-" ++ n,"--" ++ n)

/-- Letters that are short for a long name. -/
def aliases : List (String × String) := [("-b","--format"),("-F","--filter"),("-G","--gpsize")]

/-- The names that the tables have with one dash. -/
def flips : List String :=
  ["Bdynamic","Bgroup","Bno-symbolic","Bshareable","Bstatic","Bsymbolic","Bsymbolic-functions","EL","Qy","Ttext-segment",
   "call_shared","dn","dy","flto","non_shared","nostdlib","pie","plugin"]

/-- Each of them with two dashes, and with one. -/
def flipped : List (String × String) := flips.map fun n => ("--" ++ n,"-" ++ n)

/-- Other names for options that the tables have. -/
def dashes : List (String × String) := twice (firstSingles ++ negativeSingles ++ lastSingles) ++ (aliases ++ twice valuedSingles) ++ flipped

/-- These add a directory, because the parser stops before the first one that names a file. -/
def runpaths : List (String × String) := [("-R","--rpath"),("-just-symbols","--rpath"),("--just-symbols","--rpath")]

/-- The rows of `double`. -/
def doubles : List (String × String) := dashes ++ runpaths

theorem in_dashes {r : String × String} (h : r ∈ dashes) : r ∈ aliases ∨ r ∈ twice singles ∨ r ∈ flipped := by
  simp only [dashes,singles,twice,List.map_append,List.mem_append] at h ⊢
  tauto

set_option maxRecDepth 2000 in
theorem parse_first (a : Str) : bald_args_words.double.first a = ok ((pick (twice firstSingles) a).map str) := by
  simp only [bald_args_words.double.first,core.str.traits.PartialEqStr.eq,bind_ok,
    twice,firstSingles,List.map_cons,List.map_nil,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite (Option.map str),apply_ite ok,Option.map_some,Option.map_none]
  rfl

set_option maxRecDepth 2000 in
theorem parse_negative (a : Str) : bald_args_words.double.negative a = ok ((pick (twice negativeSingles) a).map str) := by
  simp only [bald_args_words.double.negative,core.str.traits.PartialEqStr.eq,bind_ok,
    twice,negativeSingles,List.map_cons,List.map_nil,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite (Option.map str),apply_ite ok,Option.map_some,Option.map_none]
  rfl

set_option maxRecDepth 2000 in
theorem parse_last (a : Str) : bald_args_words.double.last a = ok ((pick (twice lastSingles) a).map str) := by
  simp only [bald_args_words.double.last,core.str.traits.PartialEqStr.eq,bind_ok,
    twice,lastSingles,List.map_cons,List.map_nil,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite (Option.map str),apply_ite ok,Option.map_some,Option.map_none]
  rfl

set_option maxRecDepth 2000 in
theorem parse_valued (a : Str) : bald_args_words.double.valued a = ok ((pick (aliases ++ twice valuedSingles) a).map str) := by
  simp only [bald_args_words.double.valued,core.str.traits.PartialEqStr.eq,bind_ok,
    aliases,List.cons_append,List.nil_append,twice,valuedSingles,List.map_cons,List.map_nil,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite (Option.map str),apply_ite ok,Option.map_some,Option.map_none]
  rfl

theorem parse_single (a : Str) : bald_args_words.double.single a = ok ((pick flipped a).map str) := by
  simp only [bald_args_words.double.single,core.str.traits.PartialEqStr.eq,bind_ok,
    flipped,flips,List.map_cons,List.map_nil,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite (Option.map str),apply_ite ok,Option.map_some,Option.map_none]
  rfl

theorem parse_directory (a : Str) : bald_args_words.double.directory a = ok ((pick runpaths a).map str) := by
  simp only [bald_args_words.double.directory,core.str.traits.PartialEqStr.eq,bind_ok,runpaths,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite (Option.map str),apply_ite ok,Option.map_some,Option.map_none]

theorem parse_double (a : Str) : bald_args_words.double.double a = ok ((pick doubles a).map str) := by
  have whole : pick doubles a = (((((pick (twice firstSingles) a).or (pick (twice negativeSingles) a)).or
      (pick (twice lastSingles) a)).or (pick (aliases ++ twice valuedSingles) a)).or (pick flipped a)).or (pick runpaths a) := by
    simp only [doubles,dashes,twice,List.map_append,pick_append (_ ++ _),pick_append (List.map _ _) (List.map _ _)]
  rw [whole]
  simp only [bald_args_words.double.double,parse_first,parse_negative,parse_last,parse_valued,parse_single,parse_directory,bind_ok]
  cases pick (twice firstSingles) a <;> cases pick (twice negativeSingles) a <;> cases pick (twice lastSingles) a <;>
    cases pick (aliases ++ twice valuedSingles) a <;> cases pick flipped a <;> rfl

/-- The options of `Choice::parse`, and the values that it knows. -/
def choices : List (String × List (String × Choice)) :=
  [("--icf",[("none",.Folding .None),("safe",.Folding .Safe),("all",.Folding .All)]),
   ("--hash-style",[("sysv",.Hash .Sysv),("gnu",.Hash .Gnu),("both",.Hash .Both)]),
   ("--orphan-handling",[("place",.Orphans .Place),("warn",.Orphans .Warn),("error",.Orphans .Error),
     ("discard",.Orphans .Discard)]),
   ("--unresolved-symbols",[("ignore-all",.Undefined .IgnoreAll),("report-all",.Undefined .ReportAll),
     ("ignore-in-object-files",.Undefined .IgnoreInObjectFiles),
     ("ignore-in-shared-libs",.Undefined .IgnoreInSharedLibs)]),
   ("--build-id",[("none",.Identity .Off),("uuid",.Identity .Random),("sha1",.Identity (.Hash .Sha1)),("tree",.Identity (.Hash .Sha1)),
     ("md5",.Identity (.Hash .Md5)),("fast",.Identity (.Hash .Fast))]),
   ("--compress-debug-sections",[("none",.Compression .None),("zlib",.Compression .Zlib),
     ("zlib-gabi",.Compression .Zlib),("zstd",.Compression .Zstd)]),
   ("--pack-dyn-relocs",[("none",.Packing false),("relr",.Packing true)]),
   ("--demangle",[("none",.Mangled true),("auto",.Mangled false),("gnu-v3",.Mangled false),("java",.Mangled false),("gnat",.Mangled false),
     ("dlang",.Mangled false),("rust",.Mangled false)]),
   ("--sort-common",[("descending",.Commons .Descending),("ascending",.Commons .Ascending)]),
   ("--sort-section",[("name",.Sections .SortByName),("alignment",.Sections .SortByAlignment)]),
   -- Every text is a value of this one.
   ("--package-metadata",[])]

/-- What `Choice::parse` makes of an option and its value. The reference reads `zstd`, but it cannot compress with it. -/
def choice (w x : String) : Option Choice := if x = "zstd" then none else (choices.lookup w).bind (·.lookup x)

theorem of_choice {w x : String} {c} (h : choice w x = some c) :
    x ≠ "zstd" ∧ ∃ rows, choices.lookup w = some rows ∧ rows.lookup x = some c := by
  unfold choice at h
  split at h
  · cases h
  · rename_i other
    exact ⟨other,Option.bind_eq_some_iff.mp h⟩

/-- The options of `Choice::parse` that take an address. -/
def bases : List String := ["--image-base","-Ttext-segment","-Ttext","-Tdata","-Tbss"]

/-- What such an option asks for. -/
def placing (a : Str) : Option (Std.U64 → Choice) :=
  if a = str "--image-base" ∨ a = str "-Ttext-segment" then some .Base else if a = str "-Ttext" then some .Text
  else if a = str "-Tdata" then some .Data else if a = str "-Tbss" then some .Bss else none

theorem parse_choice (a x : Str) : Choice.parse a x = match placing a with
    | some f => do
      let v ← bald_args_words.number.address x
      ok (v.map f)
    | none => ok ((pick choices a).bind (pick · x)) := by
  unfold placing Choice.parse
  simp only [core.str.traits.PartialEqStr.eq,bind_ok,toStr_str,decide_eq_true_eq]
  by_cases one : a = str "--image-base"
  · simp only [eq_true one,↓reduceIte,true_or]
    congr 1
    funext v
    cases v <;> simp [core.option.Try.branch]
  by_cases two : a = str "-Ttext-segment"
  · simp only [eq_false one,eq_true two,↓reduceIte,or_true]
    congr 1
    funext v
    cases v <;> simp [core.option.Try.branch]
  simp only [one,two,↓reduceIte,or_self]
  by_cases three : a = str "-Ttext"
  · simp only [eq_true three,↓reduceIte]
    congr 1
    funext v
    cases v <;> simp [core.option.Try.branch]
  by_cases four : a = str "-Tdata"
  · simp only [eq_false three,eq_true four,↓reduceIte]
    congr 1
    funext v
    cases v <;> simp [core.option.Try.branch]
  by_cases five : a = str "-Tbss"
  · simp only [eq_false three,eq_false four,eq_true five,↓reduceIte]
    congr 1
    funext v
    cases v <;> simp [core.option.Try.branch]
  simp only [three,four,five,↓reduceIte,choice.folding,choice.compression,bald_args_build_id.styled,
    bald_args_words.keyword.relative,bald_args_words.keyword.descending,bald_args_words.keyword.by_name,bald_args_words.keyword.mangled,
    bald_args_values.hash_style,bald_args_values.orphans,bald_args_values.unresolved,
    core.str.traits.PartialEqStr.eq,bind_ok,choices,pick,decide_eq_true_eq,toStr_str,
    ite_then,ite_pull,core.option.Try.branch,core.option.FromResidual.from_residual,Option.bind_some,Option.bind_none,apply_ite ok,ite_self,Bool.false_eq_true]

#print axioms attached_eq
#print axioms parse_double
#print axioms parse_feature
#print axioms parse_choice
#print axioms parse_hint
#print axioms parse_request
#print axioms parse_target
#print axioms parse_setting
#print axioms parse_named
end CommandTables
