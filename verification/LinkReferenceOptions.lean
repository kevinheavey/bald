import LinkReferenceJob

/-! The command line shared by every output kind. Names and settings
follow GNU ld. An option is either applied here, recorded for a
producer to accept or refuse, or listed below as having no effect on
the linked program. Everything else is an error. -/
namespace LinkReference.Command
open LinkObjects LinkResolve ScriptSource

def usage :=
  "usage: link-reference [-o FILE] [-static|-pie|-static-pie|-shared] [OPTION | OBJECT | ARCHIVE | LIBRARY | -l NAME " ++
  "| --start-group INPUT... --end-group]... (options are described in clanker-docs/link-reference.md)"

def invalid (reason : String) : ResultOf α := throw s!"{reason}\n{usage}"

def symbol (raw : String) : ResultOf SymbolName := do
  let xs := raw.toUTF8.data.toList.map UInt8.toNat
  if h : xs ≠ [] ∧ 0 ∉ xs ∧ ∀ x ∈ xs, x < 256 then
    return ⟨xs,h.1,h.2.1,h.2.2⟩
  throw "invalid symbol name"

private def number (s : String) : ResultOf Nat := do
  let hex := s.startsWith "0x" || s.startsWith "0X"
  let digits := if hex then (s.drop 2).toString else s
  if digits.isEmpty || (!hex && digits.length > 1 && digits.startsWith "0") then
    invalid s!"expected a decimal or 0x number, found {s}"
  let base := if hex then 16 else 10
  let mut value := 0
  for c in digits.toList do
    let d := "0123456789abcdef".toList.idxOf c.toLower
    if d ≥ base then invalid s!"expected a decimal or 0x number, found {s}"
    value := value * base + d
    if value ≥ 2^64 then throw "assignment outside ELF64"
  return value

private def definition (raw : String) : ResultOf Assignment := do
  let [name,value] := raw.splitOn "=" | invalid s!"expected NAME=VALUE, found {raw}"
  return ⟨← symbol name,← number value,none⟩

structure State where
  job : Job := {}
  /-- An earlier image to update instead of starting from nothing. -/
  repair : Option String := none
  flags : Flags := {}
  saved : List Flags := []
  /-- The open groups, innermost first. -/
  groups : List (Array ScriptSource.Argument) := []
  dynamicLinker : Bool := true
  warnings : List String := []

def State.link (s : State) (f : Job → Job) : State := {s with job := f s.job}
def State.options (s : State) (f : LinkOptions → LinkOptions) := s.link fun j => {j with options := f j.options}
def State.relaxation (s : State) (f : Relaxation → Relaxation) :=
  s.link fun j => {j with relaxation := f j.relaxation}
def State.loading (s : State) (f : Loading → Loading) := s.link fun j => {j with loading := f j.loading}
def State.output' (s : State) (f : Dynamic.OutputOptions → Dynamic.OutputOptions) :=
  s.loading fun l => {l with output := f l.output}
def State.loader (s : State) (f : Dynamic.LoaderFlags → Dynamic.LoaderFlags) :=
  s.output' fun o => {o with loader := f o.loader}
def State.kind (s : State) (k : Kind) := s.link ({· with kind := k})

def State.addInput (s : State) (x : ScriptSource.Argument) : State :=
  match s.groups with
  | xs::outer => {s with groups := xs.push x :: outer}
  | [] => s.link fun j => {j with inputs := j.inputs ++ [.input x]}

def State.add (s : State) (path : String) : State := s.addInput (.file path s.flags)

/-- Performance settings, unused plugin settings and requests for what
this linker always does. Debug sections are never copied, the stack is
never executable and text is never relocated by the loader. -/
def inert := ["no-pie-warning","threads","no-threads","fork","no-fork","stats","no-stats",
  "no-keep-memory","reduce-memory-overheads","no-map-whole-files","strip-debug","fatal-warnings",
  "no-fatal-warnings","no-warn-mismatch","warn-execstack","no-warn-execstack","no-warn-rwx-segments",
  "warn-common","no-warn-common","warn-once","color-diagnostics","sort-common","no-add-needed",
  "no-copy-dt-needed-entries","no-ld-generated-unwind-info"]

/-- Libraries behind the shared inputs are not searched, so -rpath-link
has nothing to do. -/
def inertValue := ["plugin","plugin-opt","threads","thread-count","sort-common","rpath-link",
  "hash-size","color-diagnostics"]

/-- Loader settings of -z. Kernel and page layout tuning has no effect
on a correct program, and the layout may differ from GNU ld's. -/
def keyword (s : State) (word : String) : ResultOf State := do
  let name::value := word.splitOn "=" | invalid s!"unknown keyword -z {word}"
  let s := s.link fun j => {j with given := j.given ++ ["-z " ++ name]}
  if !value.isEmpty then
    match name with
    | "max-page-size" =>
      let size ← number ("=".intercalate value)
      unless 4096 ≤ size && size ≤ 2^30 && 2^size.log2 == size do invalid s!"invalid page size {size}"
      return s.loading ({· with pageSize := size})
    | "common-page-size" => return s
    | _ => invalid s!"unknown keyword -z {word}"
  match word with
  | "now" => return s.loading ({· with now := true})
  | "lazy" => return s.loading ({· with now := false})
  | "relro" => return s.output' ({· with relro := true})
  | "norelro" => return s.output' ({· with relro := false})
  | "defs" => return s.loading ({· with noUndefined := true})
  | "undefs" => return s.loading ({· with noUndefined := false})
  | "origin" => return s.loader ({· with origin := true})
  | "nodelete" => return s.loader ({· with noDelete := true})
  | "nodlopen" => return s.loader ({· with noOpen := true})
  | "initfirst" => return s.loading ({· with initFirst := true})
  | "interpose" => return s.loading ({· with interpose := true})
  | "nodefaultlib" => return s.loading ({· with noDefaultLibraries := true})
  | "pack-relative-relocs" => return s.link ({· with packRelative := some true})
  | "nopack-relative-relocs" => return s.link ({· with packRelative := some false})
  | "execstack" => return s.loading ({· with executableStack := true})
  | "noexecstack" => return s.loading ({· with executableStack := false})
  | "text" | "separate-code" | "noseparate-code" | "combreloc" | "nocombreloc" | "ibtplt" => return s
  | _ => invalid s!"unknown keyword -z {word}"

def emulations : List (String × Nat) :=
  [("elf_x86_64",62),("aarch64linux",183),("aarch64elf",183),("elf64lriscv",243),
   ("elf64lppc",21),("elf64loongarch",258)]

/-- Options without an argument, named without their leading dashes. -/
def nullary (name : String) : Option (State → ResultOf State) :=
  let flag := fun (f : State → State) => some fun s => pure (f s)
  match name with
  | "shared" | "Bshareable" => flag (·.kind .shared)
  | "pie" | "pic-executable" => flag (·.kind .pie)
  | "no-pie" | "no-pic-executable" => flag (·.kind .executable)
  | "static-pie" => flag fun s => {s.kind .staticPie with flags.static := true}
  | "static" | "Bstatic" | "dn" | "non_shared" => flag ({· with flags.static := true})
  | "Bdynamic" | "dy" | "call_shared" => flag ({· with flags.static := false})
  | "no-dynamic-linker" => flag ({· with dynamicLinker := false})
  | "as-needed" => flag ({· with flags.asNeeded := true})
  | "no-as-needed" => flag ({· with flags.asNeeded := false})
  | "whole-archive" => flag ({· with flags.whole := true})
  | "no-whole-archive" => flag ({· with flags.whole := false})
  | "push-state" => flag fun s => {s with saved := s.flags :: s.saved}
  | "pop-state" => some fun s => do
    let flags::saved := s.saved | invalid "--pop-state without --push-state"
    return {s with flags,saved}
  | "start-group" => flag fun s => {s with groups := #[]::s.groups}
  | "end-group" => some fun s => do
    let xs::outer := s.groups | invalid "--end-group without --start-group"
    let s := {s with groups := outer}
    -- Empty library lists from a build system have no search boundary.
    return if xs.isEmpty then s else s.addInput (.group xs.toList)
  | "fortran-common" => flag (·.options ({· with archiveMode := .fortran}))
  | "no-fortran-common" => flag (·.options ({· with archiveMode := .lazy}))
  | "eh-frame-hdr" => flag (·.link ({· with frameHeader := true}))
  | "no-eh-frame-hdr" => flag (·.link ({· with frameHeader := false}))
  | "nostdlib" => flag (·.link ({· with systemDirs := false}))
  | "gc-sections" => flag (·.link ({· with gc := true}))
  | "no-gc-sections" => flag (·.link ({· with gc := false}))
  | "optimize-layout" => flag (·.relaxation ({· with optimizeLayout := true}))
  | "extend-branches" => flag (·.relaxation ({· with extendBranches := true}))
  | "relax-gp" => flag (·.relaxation ({· with gp := some true}))
  | "no-relax-gp" => flag (·.relaxation ({· with gp := some false}))
  | "relax-fast" => flag (·.relaxation ({· with relax := some true, fast := true}))
  | "relax" => flag (·.relaxation ({· with relax := some true, fast := false}))
  | "no-relax" => flag (·.relaxation ({· with relax := some false, fast := false}))
  | "no-undefined" => flag (·.loading ({· with noUndefined := true}))
  | "allow-shlib-undefined" => flag (·.loading ({· with openLibraries := some true}))
  | "no-allow-shlib-undefined" => flag (·.loading ({· with openLibraries := some false}))
  | "undefined-version" => flag (·.loading ({· with strictVersions := false}))
  | "no-undefined-version" => flag (·.loading ({· with strictVersions := true}))
  | "export-dynamic" => flag (·.loading ({· with exportDynamic := true}))
  | "no-export-dynamic" => flag (·.loading ({· with exportDynamic := false}))
  | "enable-new-dtags" => flag (·.output' ({· with newDtags := true}))
  | "disable-new-dtags" => flag (·.output' ({· with newDtags := false}))
  | "Bsymbolic" => flag (·.loading ({· with binding := .all}))
  | "Bsymbolic-functions" => flag (·.loading ({· with binding := .functions}))
  | "Bno-symbolic" => flag (·.loading ({· with binding := .ordinary}))
  | "glibc" => flag (·.loading ({· with glibc := true}))
  | "strip-all" | "discard-all" | "discard-locals" => flag id
  | "build-id" => flag (·.loading ({· with buildId := true}))
  | _ => if inert.contains name then flag id else none

/-- Options with an argument, given as the next word or after "=". -/
def valued (name : String) : Option (State → String → ResultOf State) :=
  if inertValue.contains name then some fun s _ => pure s else
  match name with
  | "output" => some fun s x => pure (s.link ({· with output := x}))
  | "repair" => some fun s x => pure {s with repair := some x}
  | "entry" => some fun s x => do
    let start ← symbol x
    return (s.options ({· with start})).link ({· with explicitEntry := true})
  | "undefined" => some fun s x => do
    let n ← symbol x
    return s.options fun o => {o with forced := o.forced ++ [n]}
  | "defsym" => some fun s x => do
    let d ← definition x
    return s.options fun o => {o with definitions := o.definitions ++ [d]}
  | "init" => some fun s x => pure (s.loading ({· with init := x}))
  | "fini" => some fun s x => pure (s.loading ({· with fini := x}))
  | "sysroot" => some fun s x => pure (s.link ({· with sysroot := if x == "/" then "" else x}))
  | "library-path" => some fun s x => pure (s.link fun j => {j with dirs := j.dirs ++ [x]})
  | "library" => some fun s x => pure (s.add ("-l" ++ x))
  | "script" => some fun s x => do
    if !s.groups.isEmpty then invalid "--script inside a group"
    if s.job.inputs.any (fun | .script p _ => p == x | _ => false) then
      invalid s!"script {x} is given twice"
    return s.link fun j => {j with inputs := j.inputs ++ [.script x s.flags]}
  | "orphan-handling" => some fun s x => do
    let policy : Relr.Dynamic.Script.OrphanPolicy ← match x with
      | "place" => pure .place
      | "warn" => pure .warn
      | "error" => pure .error
      | "discard" => pure .discard
      | _ => invalid "expected place, warn, error or discard for --orphan-handling"
    return s.options ({· with orphanPolicy := some policy})
  | "flavor" => some fun s x => do
    match x with
    | "ld.bfd" => return s.options ({· with flavor := some .gnu, archiveMode := .gnu})
    | "ld.lld" => return s.options fun o =>
      {o with flavor := some .lld, archiveMode := if o.archiveMode == .gnu then .lazy else o.archiveMode}
    | _ => invalid "expected ld.bfd or ld.lld for --flavor"
  | "archive-mode" => some fun s x => do
    unless x == "gnu" do invalid "expected gnu for --archive-mode"
    return s.options ({· with archiveMode := .gnu})
  | "z" => some keyword
  | "m" => some fun s x => do
    let some machine := emulations.lookup x | invalid s!"unsupported emulation {x}"
    return s.link ({· with machine := some machine})
  | "dynamic-linker" => some fun s x =>
    pure {s.loading ({· with interpreter := some x}) with dynamicLinker := true}
  | "soname" => some fun s x => pure (s.loading ({· with soname := some x}))
  | "rpath" => some fun s x => pure (s.loading fun l => {l with rpaths := l.rpaths ++ [x]})
  | "version-script" => some fun s x => do
    if s.job.loading.versionScript.isSome then invalid "only one version script is supported"
    return s.loading ({· with versionScript := some x})
  | "dynamic-list" => some fun s x => pure (s.loading fun l => {l with dynamicLists := l.dynamicLists ++ [x]})
  | "hash-style" => some fun s x => do
    let hashStyle : Dynamic.HashStyle ← match x with
      | "sysv" => pure .sysv
      | "gnu" => pure .gnu
      | "both" => pure .both
      | _ => invalid "expected sysv, gnu or both for --hash-style"
    return s.output' ({· with hashStyle})
  | "pack-dyn-relocs" => some fun s x => do
    -- GNU packing takes priority and also requests the loader capability.
    match x with
    | "relr" => return s.output' ({· with packRelative := true})
    | "none" => return s.output' ({· with packRelative := false})
    | _ => invalid "expected relr or none for --pack-dyn-relocs"
  | "build-id" => some fun s x => do
    unless ["none","sha1"].contains x do invalid "expected none or sha1 for --build-id"
    return s.loading ({· with buildId := x == "sha1"})
  | "default-version" => some fun s x => pure (s.loading ({· with defaultVersion := some x}))
  | "host" => some fun s x => pure (s.loading ({· with host := some x}))
  | "rust-std" => some fun s x => pure (s.loading ({· with rustStd := some x}))
  | "runtime-library" => some fun s x => pure (s.loading fun l => {l with runtime := l.runtime ++ [x]})
  | _ => none

/-- Options whose argument is present only after "=". -/
def optionalValue := ["build-id","threads","color-diagnostics","sort-common"]

def short : List (Char × String) :=
  [('o',"output"),('e',"entry"),('u',"undefined"),('T',"script"),('L',"library-path"),
   ('l',"library"),('z',"z"),('m',"m"),('h',"soname"),('I',"dynamic-linker"),('R',"rpath")]

def shortNullary : List (String × String) :=
  [("-E","export-dynamic"),("-(","start-group"),("-)","end-group"),("-s","strip-all"),
   ("-S","strip-debug"),("-x","discard-all"),("-X","discard-locals")]

/-- A long name can follow one dash, except where GNU ld reads the
first letter as a short option with an attached argument. -/
def longName (arg : String) : Option String :=
  if arg.startsWith "--" then some (arg.drop 2).toString
  else if !arg.startsWith "-" || arg.length < 3 then none
  else
    let raw := (arg.drop 1).toString
    let name := (raw.splitOn "=").headD ""
    if name.length < 2 || ["o","l"].any (name.startsWith ·) then none
    else if (nullary name).isSome || (valued name).isSome then some raw else none

def apply (s : State) (name : String) (f : State → ResultOf State) : ResultOf State := do
  f (s.link fun j => {j with given := j.given ++ ["--" ++ name]})

def parse (s : State) : List String → ResultOf State
  | [] => do
    if !s.groups.isEmpty then invalid "--start-group without --end-group"
    return s
  | "--" :: rest => do
    if !s.groups.isEmpty then invalid "-- inside a group"
    return s.link fun j => {j with inputs := j.inputs ++ rest.map (.literal · s.flags)}
  | arg :: rest => do
    if let some raw := longName arg then
      let name::value := raw.splitOn "=" | invalid s!"unknown option {arg}"
      if name.length < 2 then invalid s!"unknown option {arg}"
      if !value.isEmpty then
        let some f := valued name | invalid s!"unknown option {arg}"
        return ← parse (← apply s name (f · ("=".intercalate value))) rest
      if (valued name).isSome && !optionalValue.contains name then
        let some f := valued name | invalid s!"unknown option {arg}"
        let value::tail := rest | invalid s!"missing argument to {arg}"
        return ← parse (← apply s name (f · value)) tail
      let some f := nullary name | invalid s!"unknown option {arg}"
      return ← parse (← apply s name f) rest
    if !arg.startsWith "-" || arg == "-" then return ← parse (s.add arg) rest
    if let some name := shortNullary.lookup arg then
      let some f := nullary name | invalid s!"unknown option {arg}"
      return ← parse (← apply s name f) rest
    -- Optimization levels only trade link time for file size.
    if arg.startsWith "-O" then return ← parse s rest
    let some name := (arg.toList[1]?).bind (short.lookup ·) | invalid s!"unknown option {arg}"
    let some f := valued name | invalid s!"unknown option {arg}"
    if arg.length > 2 then return ← parse (← apply s name (f · (arg.drop 2).toString)) rest
    let value::tail := rest | invalid s!"missing argument to {arg}"
    parse (← apply s name (f · value)) tail

/-- Settle the output kind once every option has been read. A PIE
without an interpreter has to relocate itself. -/
def State.finish (s : State) : ResultOf State := do
  if s.job.kind == .pie && !s.dynamicLinker then return s.kind .staticPie
  if s.job.kind == .executable && s.dynamicLinker && s.job.loading.interpreter.isSome then
    if s.job.given.contains "--static" then invalid "-static conflicts with --dynamic-linker"
    return s.kind .dynamic
  if s.job.kind == .pie && s.job.loading.interpreter.isNone then
    invalid "a PIE needs --dynamic-linker PATH or --no-dynamic-linker"
  return s

end LinkReference.Command
