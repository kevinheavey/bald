import LinkReferenceScriptSource
import LinkReferenceDynamicSymbolic
import LinkFinishOptions
import SystemLinkOptions

/-! One link, as the command line describes it. Every output kind and
machine starts from this job and passes through the same stages:

1. read: open the inputs in order, resolving -l names, scripts, groups
   and archives (LinkReferenceReader)
2. select: extract archive members, drop unneeded shared libraries and
   duplicate COMDAT groups, bind each name to a definition
3. collect: with --gc-sections, keep only what the roots reach
4. place: pack the kept sections and generated tables, assign addresses
5. relocate: compute each field at its final address
6. write: emit the ELF file, then reopen it and check that a loader
   would see the planned contents before publishing it

A last stage writes the symbol table, debug information and other parts
of the file that no loader reads (LinkFinishStage).

SystemLink carries out stages 2 to 6 for all output with a loader, a C
library or its own relocation code. LinkReferenceStaticLink does so for
other programs at a fixed address. -/
namespace LinkReference.Command
open LinkObjects LinkResolve

inductive Kind where
  /-- At a fixed address, without a dynamic loader. -/
  | executable
  /-- At a fixed address, with a dynamic loader. -/
  | dynamic
  | staticPie
  | pie
  | shared
  deriving DecidableEq, Repr

def Kind.describe : Kind → String
  | .executable => "a static executable"
  | .dynamic => "a dynamic executable"
  | .staticPie => "a static PIE"
  | .pie => "a dynamic PIE"
  | .shared => "a shared object"

/-- Settings of the instruction editing passes. An unset choice
follows the default of the target. -/
structure Relaxation where
  relax : Option Bool := none
  fast : Bool := false
  gp : Option Bool := none
  extendBranches : Bool := false
  optimizeLayout : Bool := false

/-- `--defsym`: a number, or another symbol with an offset. -/
structure Definition where
  name : String
  target : Option String
  value : Int
  deriving Repr, Inhabited

/-- What happens to references without a definition. -/
structure Missing where
  /-- They count as weak: all of them, or those listed. -/
  ignore : Bool := false
  names : List String := []
  /-- They also count as weak, but print a message for each. -/
  report : Bool := false
  /-- Turn messages into errors. -/
  fatal : Bool := false
  /-- Print no messages, so that none becomes an error. -/
  quiet : Bool := false
  /-- `--noinhibit-exec`: write the output in spite of undefined names and several definitions, and print messages for them. -/
  force : Bool := false

structure Loading where
  /-- Keep a certain sequence of AArch64 instructions away from the end of
  a page, where some processors execute it wrongly. -/
  erratum843419 : Bool := false
  interpreter : Option String := none
  soname : Option String := none
  init : String := "_init"
  fini : String := "_fini"
  versionScript : Option String := none
  /-- Names that the version script makes public must have a definition. -/
  strictVersions : Bool := false
  /-- Files with patterns of names to export, and whether each one is a
  --dynamic-list, which leaves only its names open to interposition. -/
  lists : List (String × Bool) := []
  /-- Patterns given on the command line. -/
  exports : List String := []
  /-- Patterns of names to look for in archives. -/
  globs : List String := []
  /-- One of the built-in dynamic lists is in use. -/
  listed : Bool := false
  exportData : Bool := false
  now : Bool := false
  binding : Dynamic.LocalBinding := .ordinary
  /-- Weak definitions stay open to interposition. -/
  strongOnly : Bool := false
  output : Dynamic.OutputOptions := {}
  rpaths : List String := []
  /-- Where to look for the libraries that other libraries need. -/
  nearby : List String := []
  exportDynamic : Bool := false
  /-- Section collection keeps what other modules could use. -/
  keepExported : Bool := false
  noUndefined : Bool := false
  /-- Whether libraries may keep unresolved references. By default only
  a shared object allows them. -/
  openLibraries : Option Bool := none
  executableStack : Bool := false
  pageSize : Nat := 4096
  /-- DT_FLAGS_1 bits which have no setting of their own. -/
  flags : Nat := 0
  /-- Other tags which name something, such as DT_FILTER. -/
  tags : List (Nat × String) := []
  /-- The size of PT_GNU_STACK. -/
  stack : Nat := 0
  /-- CET properties which hold whatever the inputs say. -/
  properties : Nat := 0
  /-- The address of an executable that cannot move. -/
  base : Option Nat := none
  /-- Addresses of output sections, from -Ttext and --section-start. The last one for a name counts. -/
  starts : List (String × Nat) := []
  magic : SystemLink.Magic := .demand
  /-- `--sort-section`. -/
  order : Option SystemLink.SortKey := none
  copies : Bool := true
  /-- A weak name that nothing defines is null, instead of left to the loader. -/
  weakNull : Bool := false
  /-- `-z unique`: `dlmopen` uses the copy of the library that is there. -/
  lone : Bool := false
  /-- PLT entries return to their target, so that the processor cannot mispredict it. -/
  retpoline : Bool := false
  /-- Keep the first of several definitions. -/
  multiple : Bool := false
  /-- Whether STB_GNU_UNIQUE symbols keep that binding. -/
  unique : Bool := true
  definitions : List Definition := []
  /-- The names that these refer to, each with the number of inputs before the option. Inside a group, that is the number before the group, and then the
  number of the group's items before the option. -/
  asks : List (String × Nat × Option Nat) := []
  required : List String := []
  missing : Missing := {}

/-- What the command asks to be told about, and what it does not accept. -/
structure Reports where
  /-- How often `--trace` came. -/
  trace : Nat := 0
  archiveStats : Option String := none
  whyExtract : Option String := none
  /-- `--print-gc-sections`, `--cref` and `--print-memory-usage`. -/
  collected : Bool := false
  cross : Bool := false
  memory : Bool := false
  /-- `--error-execstack` and `--error-rwx-segments`, and whether the warnings they turn into errors are on. -/
  stackError : Bool := false
  stackWarning : Bool := true
  codeError : Bool := false
  codeWarning : Bool := true

/-- What a link tells the caller besides its output. -/
structure Notes where
  warnings : List String := []
  /-- Text for standard output. -/
  report : String := ""
  /-- Lines for standard error that are no warnings. -/
  remarks : List String := []
  /-- Every file that was read, in link order. -/
  files : List String := []
  /-- Of the objects that a link selects, the positions of those that the command names itself instead of an
  archive's members. Only the static stages for x86-64 and the system stages say this. -/
  named : List Nat := []

structure Job where
  kind : Kind := .executable
  machine : Option Nat := none
  inputs : List ScriptSource.Item := []
  dirs : List String := []
  sysroot : String := ""
  /-- LLD's `--chroot`: what stands in front of the absolute path of each file that the link reads. -/
  chroot : String := ""
  /-- Whether -l also searches the directories of the installed system. -/
  systemDirs : Bool := true
  /-- Where the image goes. GNU ld names the base version of a shared
  object after this file. -/
  output : String := "a.out"
  options : LinkOptions := {}
  explicitEntry : Bool := false
  /-- -static came first, so that no shared library can join, even after -Bdynamic. -/
  fixed : Bool := false
  gc : Bool := false
  frameHeader : Bool := false
  packRelative : Option Bool := none
  relaxation : Relaxation := {}
  loading : Loading := {}
  finish : LinkFinish.Options := {}
  reports : Reports := {}
  /-- Names from -y. -/
  traced : List String := []
  /-- Rules for make with every file that the link read. -/
  dependencies : Option String := none
  /-- Every option that was present, under its full name. A producer
  refuses those it would otherwise have to ignore. Keywords of -z have
  their own entries. -/
  given : List String := []

/-- What GNU ld adds to `lib` for the libraries of a machine whose systems can have others too. -/
def librarySuffixes : SystemLink.Machine → List String
  | .x86 | .loongarch | .power | .s390 | .sparc => ["64"]
  | .riscv => ["64/lp64d","64"]
  | .x32 => ["x32"]
  | .i386 | .ppc32 => ["32"]
  | .aarch64 | .arm | .m68k | .sh => []

/-- Searched after every -L, as by GNU ld on Debian and Ubuntu. -/
def standardDirs (machine : SystemLink.Machine) : List String :=
  let name := machine.triple
  let suffixes := librarySuffixes machine
  let roots := ["/usr/local/lib","/lib","/usr/lib"]
  let tools := if machine == .x32 then "/usr/x86_64-linux-gnu/lib" else "/usr/"++name++"/lib"
  let (more,late,other) := match machine with
    | .x86 => (["/usr/lib/x86_64-linux-gnu64"],[],[])
    | .x32 => (roots.map (·++"/i386-linux-gnu"),["/usr/lib/x86_64-linux-gnu"],[])
    | .i386 => (["/usr/lib/x86_64-linux-gnu32"],["/usr/lib/x86_64-linux-gnu"],["/usr/x86_64-linux-gnu/lib32"])
    | _ => ([],[],[])
  (roots.map (·++"/"++name) ++ more ++ roots.flatMap (fun r => suffixes.map (r++·)) ++ late ++ roots ++
    suffixes.map (tools++·) ++ other ++ [tools]).map ("="++·)

/-- The machine that -m names, or else the one of these programs. -/
def Job.wanted (j : Job) : SystemLink.Machine := (j.machine.bind SystemLink.Machine.ofCode).getD .x86

/-- LLD has no directories of its own. Those of this system are not the ones of a link below another root. -/
def Job.searchDirs (j : Job) : List String :=
  (j.dirs ++ if j.systemDirs && j.chroot.isEmpty then standardDirs j.wanted else []).map (ScriptSource.rooted j.sysroot)

/-- The last of these options that was present. -/
def Job.last (j : Job) (names : List String) : Option String := j.given.reverse.find? names.contains

/-- Read-only data can lie in the load of the code. GNU ld does this for `-z noseparate-code`, and LLD for `--no-rosegment`.
Neither option does this in the other linker. -/
def Job.sharesCode (j : Job) : Bool :=
  if j.options.flavor == some .lld then j.last ["--rosegment","--no-rosegment"] == some "--no-rosegment"
  else j.last ["-z separate-code","-z noseparate-code"] == some "-z noseparate-code"

/-- GNU ld refuses what `--error-execstack` is about if that comes after every `--no-error-execstack`, and the last word
about the warning is not `--no-warn-execstack`. The two pairs can stand in any order. The same goes for `rwx-segments`. -/
def Reports.strictStack (r : Reports) : Bool := r.stackError && r.stackWarning
def Reports.strictCode (r : Reports) : Bool := r.codeError && r.codeWarning

/-- The command itself decides about the stack, whatever the objects ask for. -/
def Job.stacked (j : Job) : Bool := j.given.any ["-z execstack","-z noexecstack"].contains

/-- How a job notes `--strip-all` with `--emit-relocs`. -/
def namelessRecords := "--strip-all with --emit-relocs"

/-- Whether `--noinhibit-exec` counts. In LLD, `--fatal-warnings` undoes it. -/
def Job.forced (j : Job) : Bool :=
  j.loading.missing.force && !(j.options.flavor == some .lld && j.loading.missing.fatal && !j.loading.missing.quiet)

/-- Settings that no stage here can follow. A comparison with the file of another linker can. -/
def foreignSettings := ["--unique","--compress-debug-sections=zstd","-z retpolineplt",namelessRecords]

/-- Settings of a dynamic image that only the SystemLink stages apply. -/
def loaderSettings := ["--init","--fini","--dynamic-list","--dynamic-list-data","--dynamic-list-cpp-new",
  "--dynamic-list-cpp-typeinfo","--export-dynamic-symbol","--export-dynamic-symbol-list","--allow-shlib-undefined",
  "--no-allow-shlib-undefined","--unresolved-symbols","--warn-unresolved-symbols","--ignore-unresolved-symbol",
  "--allow-multiple-definition","--image-base","--Ttext-segment","--no-gnu-unique","--filter","--auxiliary","--audit",
  "--depaudit","--Bgroup","--Bsymbolic-non-weak","--Bsymbolic-non-weak-functions","-z execstack","-z max-page-size",
  "-z undefs","-z initfirst","-z interpose","-z nodefaultlib","-z global","-z globalaudit","-z loadfltr","-z nodump",
  "-z muldefs","-z dynamic-undefined-weak","-z nodynamic-undefined-weak","-z stack-size","-z ibt","-z force-ibt","-z shstk","--fix-cortex-a53-843419","--package-metadata",
  "--Ttext","--Tdata","--Tbss","--section-start","--sort-section","--nmagic","--omagic",
  "--version-exports-section","--undefined-glob","--noinhibit-exec","--noinhibit_exec","--error-execstack","--error-rwx-segments","--print-gc-sections","--print-memory-usage"] ++ foreignSettings

/-- Settings of the finishing stage that the older dynamic command, which
writes no symbol table, would have to ignore. -/
def outputSettings := ["--relocatable","--emit-relocs","--build-id","--compress-debug-sections","--wrap",
  "--exclude-libs","--Map","--print-map","--icf","--keep-unique","--dependency-file","--require-defined"]

/-- Refuse an option rather than drop its effect. -/
def Job.refuse (j : Job) (options : List String) : ResultOf Unit := do
  if let some o := j.given.find? options.contains then
    throw s!"{o} is not supported for {j.kind.describe}"

end LinkReference.Command
