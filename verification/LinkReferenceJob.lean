import LinkReferenceScriptSource
import LinkReferenceDynamicSymbolic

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

structure Loading where
  interpreter : Option String := none
  soname : Option String := none
  init : String := "_init"
  fini : String := "_fini"
  /-- Attached to each export that has no version of its own. -/
  defaultVersion : Option String := none
  versionScript : Option String := none
  /-- Names that the version script makes public must have a definition. -/
  strictVersions : Bool := false
  dynamicLists : List String := []
  now : Bool := false
  binding : Dynamic.LocalBinding := .ordinary
  output : Dynamic.OutputOptions := {}
  rpaths : List String := []
  exportDynamic : Bool := false
  noUndefined : Bool := false
  /-- Whether libraries may keep unresolved references. By default only
  a shared object allows them. -/
  openLibraries : Option Bool := none
  executableStack : Bool := false
  pageSize : Nat := 4096
  initFirst : Bool := false
  interpose : Bool := false
  noDefaultLibraries : Bool := false
  buildId : Bool := false
  host : Option String := none
  /-- Bind to the fixed table of glibc functions instead of a file. -/
  glibc : Bool := false
  rustStd : Option String := none
  /-- Libraries reached only through another library's DT_NEEDED. -/
  runtime : List String := []

structure Job where
  kind : Kind := .executable
  machine : Option Nat := none
  inputs : List ScriptSource.Item := []
  dirs : List String := []
  sysroot : String := ""
  /-- Whether -l also searches the directories of the installed system. -/
  systemDirs : Bool := true
  /-- Where the image goes. GNU ld names the base version of a shared
  object after this file. -/
  output : String := "a.out"
  options : LinkOptions := {}
  explicitEntry : Bool := false
  gc : Bool := false
  frameHeader : Bool := false
  packRelative : Option Bool := none
  relaxation : Relaxation := {}
  loading : Loading := {}
  /-- Every option that was present, under its full name. A producer
  refuses those it would otherwise have to ignore. Keywords of -z have
  their own entries. -/
  given : List String := []

/-- Searched after every -L, as by GNU ld on Debian and Ubuntu. -/
def standardDirs : List String :=
  ["=/usr/local/lib/x86_64-linux-gnu","=/lib/x86_64-linux-gnu","=/usr/lib/x86_64-linux-gnu",
   "=/usr/local/lib64","=/lib64","=/usr/lib64","=/usr/local/lib","=/lib","=/usr/lib"]

def Job.searchDirs (j : Job) : List String :=
  (j.dirs ++ if j.systemDirs then standardDirs else []).map (ScriptSource.rooted j.sysroot)

/-- Settings of a dynamic image that only the SystemLink stages apply. -/
def loaderSettings := ["--init","--fini","--dynamic-list","--allow-shlib-undefined",
  "--no-allow-shlib-undefined","--discard-all","--discard-locals","-z execstack","-z max-page-size",
  "-z initfirst","-z interpose","-z nodefaultlib"]

/-- Refuse an option rather than drop its effect. -/
def Job.refuse (j : Job) (options : List String) : ResultOf Unit := do
  if let some o := j.given.find? options.contains then
    throw s!"{o} is not supported for {j.kind.describe}"

end LinkReference.Command
