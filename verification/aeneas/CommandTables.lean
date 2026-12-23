import CommandWords

/-! The options without a value that choose one setting, and those whose value is a name that the link
keeps: each table has the words that Bald's `parse` knows. -/
open Aeneas Aeneas.Std Result
open bald_args CommandWords
open bald_args_tables.settings (Setting)
open bald_args_tables.named (Named)
open bald_args_tables (choice.folding choice.identity choice.packing choice.compression)
open bald_args_tables.choice (Choice)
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

/-- The options of `Named::parse`. -/
def names : List (String × Named) :=
  [("-rpath",.RunPath),("--rpath",.RunPath),("-rpath-link",.LinkPath),("--rpath-link",.LinkPath),
   ("-init",.Initializer),("--init",.Initializer),("-fini",.Finalizer),("--fini",.Finalizer),
   ("--audit",.Audit),("-P",.DependencyAudit),("--depaudit",.DependencyAudit),("--filter",.Filter),
   ("-f",.Auxiliary),("--auxiliary",.Auxiliary),("--sysroot",.SystemRoot),
   ("--ignore-unresolved-symbol",.Overlooked),("--require-defined",.Required),("--keep-unique",.Unfolded),
   ("--wrap",.Wrapped),("-soname",.SharedName),("--soname",.SharedName),("-h",.SharedName),
   ("--dependency-file",.Dependencies),("-Map",.Map),("--Map",.Map)]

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

/-- The long options that take a value after `=`. -/
def attached : List String :=
  ["--output","--library","--library-path","--entry","--undefined","--rpath","-rpath",
   "--rpath-link","-rpath-link","--init","-init","--fini","-fini","--audit","--depaudit",
   "--filter","--auxiliary","--sysroot","--ignore-unresolved-symbol","--require-defined",
   "--keep-unique","--wrap","--soname","-soname","--dependency-file","-Map","--Map"]

theorem attached_eq (a : Str) : bald_args_plain.words.attached a = ok (pick (attached.map (·,())) a).isSome := by
  simp only [bald_args_plain.words.attached,core.str.traits.PartialEqStr.eq,bind_ok,
    attached,List.map_cons,List.map_nil,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite Option.isSome,apply_ite ok,Option.isSome_some,Option.isSome_none]

/-- The options of `Choice::parse`, and the values that it knows. -/
def choices : List (String × List (String × Choice)) :=
  [("--icf",[("none",.Folding .None),("safe",.Folding .Safe),("all",.Folding .All)]),
   ("--hash-style",[("sysv",.Hash .Sysv),("gnu",.Hash .Gnu),("both",.Hash .Both)]),
   ("--orphan-handling",[("place",.Orphans .Place),("warn",.Orphans .Warn),("error",.Orphans .Error),
     ("discard",.Orphans .Discard)]),
   ("--unresolved-symbols",[("ignore-all",.Undefined .IgnoreAll),("report-all",.Undefined .ReportAll),
     ("ignore-in-object-files",.Undefined .IgnoreInObjectFiles),
     ("ignore-in-shared-libs",.Undefined .IgnoreInSharedLibs)]),
   ("--build-id",[("none",.Identity none),("sha1",.Identity (some .Sha1)),("tree",.Identity (some .Sha1)),
     ("md5",.Identity (some .Md5)),("fast",.Identity (some .Fast))]),
   ("--compress-debug-sections",[("none",.Compression .None),("zlib",.Compression .Zlib),
     ("zlib-gabi",.Compression .Zlib),("zstd",.Compression .Zstd)]),
   ("--pack-dyn-relocs",[("none",.Packing false),("relr",.Packing true)])]

/-- What `Choice::parse` makes of an option and its value. -/
def choice (w x : String) : Option Choice := (choices.lookup w).bind (·.lookup x)

theorem parse_choice (a x : Str) : Choice.parse a x = ok ((pick choices a).bind (pick · x)) := by
  simp only [Choice.parse,choice.folding,choice.identity,choice.packing,choice.compression,
    bald_args_values.hash_style,bald_args_values.orphans,bald_args_values.unresolved,
    core.str.traits.PartialEqStr.eq,bind_ok,choices,pick,decide_eq_true_eq,toStr_str]
  repeat' split
  all_goals simp_all [core.option.Try.branch,pick]

#print axioms attached_eq
#print axioms parse_choice
#print axioms parse_target
#print axioms parse_setting
#print axioms parse_named
end CommandTables
