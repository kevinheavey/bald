import LinkReferenceJob
import LinkReferenceInert
import LinkFinishPackage

/-! The command line shared by every output kind. Names and settings
follow GNU ld. An option is either applied here, recorded for a
producer to accept or refuse, or listed in LinkReferenceInert as having
no effect on the linked program. Everything else is an error. -/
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

def numeral (s : String) : ResultOf Nat := do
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

/-- The name in `NAME=VALUE`, and the value if there is a `=`. -/
def cut (raw : String) : String × Option String :=
  let name := String.ofList (raw.toList.takeWhile (· != '='))
  match raw.toList.dropWhile (· != '=') with
  | [] => (name,none)
  | _::value => (name,some (String.ofList value))

/-- GNU ld and LLD read the addresses after -T and --section-start as hexadecimal. -/
def hexadecimal (s : String) : ResultOf Nat :=
  numeral (if s.startsWith "0x" || s.startsWith "0X" then s else "0x" ++ s)

/-- A name that an expression can have without quotes. `.` is an address. -/
def plainName (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || "_.$".toList.contains c) && !s.front.isDigit && s != "."

/-- `SYMBOL=NUMBER`, `SYMBOL=SYMBOL` or `SYMBOL=SYMBOL+NUMBER`. A number has no spaces around it. -/
def definition (raw : String) : ResultOf Definition := do
  let bad := fun {α : Type} => (invalid s!"expected NAME=VALUE, found {raw}" : ResultOf α)
  let (name,some value) := cut raw | bad
  let _ ← symbol name
  unless plainName name do bad
  if let .ok n := numeral value then return ⟨name,none,n⟩
  let text := value
  let value := value.trimAscii.toString
  if value.isEmpty then bad
  if value.front.isDigit then return ⟨name,none,← numeral text⟩
  let part := fun (sep : String) (sign : Int) => match value.splitOn sep with
    | [target,n] => (numeral n.trimAscii.toString).toOption.map fun n =>
      Definition.mk name (some target.trimAscii.toString) (sign*n)
    | _ => none
  let d := ((part "+" 1).or (part "-" (-1))).getD ⟨name,some value,0⟩
  unless d.target.any plainName do bad
  return d

structure State where
  job : Job := {}
  /-- An earlier image to update instead of starting from nothing. -/
  repair : Option String := none
  flags : Flags := {}
  saved : List Flags := []
  /-- The open groups, innermost first. -/
  groups : List (Array ScriptSource.Argument) := []
  /-- The innermost group was opened by --start-lib. -/
  lib : Bool := false
  dynamicLinker : Bool := true
  /-- -static came before the first input. -/
  leading : Bool := false
  /-- `--dynamic-linker` was there. Unlike `-I`, it allows shared libraries after a leading -static. -/
  lifted : Bool := false
  /-- -shared came. In GNU ld, its rules about undefined names stay if the command then asks for another kind of output. -/
  shared : Bool := false
  /-- The names after -R. For a file, GNU ld reads its symbols, which is not supported.
  Any other name is a directory for the loader. -/
  separate : List String := []
  warnings : List String := []

/-- No input came yet. -/
def State.fresh (s : State) : Bool := s.job.inputs.isEmpty && s.groups.all (·.isEmpty)

/-- GNU ld's behavior where the older reference commands differ. -/
def defaults : State :=
  { job := {
      options := {flavor := some .gnu, archiveMode := .gnu}
      loading := {output := {relro := true}} } }

def State.link (s : State) (f : Job → Job) : State := {s with job := f s.job}
def State.options (s : State) (f : LinkOptions → LinkOptions) := s.link fun j => {j with options := f j.options}
def State.relaxation (s : State) (f : Relaxation → Relaxation) :=
  s.link fun j => {j with relaxation := f j.relaxation}
def State.loading (s : State) (f : Loading → Loading) := s.link fun j => {j with loading := f j.loading}
def State.output' (s : State) (f : Dynamic.OutputOptions → Dynamic.OutputOptions) :=
  s.loading fun l => {l with output := f l.output}
def State.loader (s : State) (f : Dynamic.LoaderFlags → Dynamic.LoaderFlags) :=
  s.output' fun o => {o with loader := f o.loader}
def State.reports (s : State) (f : Reports → Reports) := s.link fun j => {j with reports := f j.reports}
def State.finishing (s : State) (f : LinkFinish.Options → LinkFinish.Options) :=
  s.link fun j => {j with finish := f j.finish}
/-- Set bits of DT_FLAGS_1. -/
def State.mark (s : State) (bits : Nat) := s.loading fun l => {l with flags := l.flags ||| bits}
def State.packed (s : State) (magic : SystemLink.Magic) := s.loading ({· with magic})
def State.missing (s : State) (f : Missing → Missing) := s.loading fun l => {l with missing := f l.missing}
/-- Whether undefined names in objects are errors in every kind of output, or in none. The last option wins. -/
def State.undefined (s : State) (refuse : Bool) :=
  (s.missing ({· with ignore := !refuse})).loading ({· with noUndefined := refuse})
/-- Export the names which match these patterns, and bind all others locally. -/
def State.listed (s : State) (patterns : List String) :=
  s.loading fun l => {l with listed := true, exports := l.exports ++ patterns}
def State.kind (s : State) (k : Kind) := s.link ({· with kind := k})

def State.addInput (s : State) (x : ScriptSource.Argument) : State :=
  match s.groups with
  | xs::outer => {s with groups := xs.push x :: outer}
  | [] => s.link fun j => {j with inputs := j.inputs ++ [.input x]}

/-- Remember where the command asks for these names. Between --start-lib and --end-lib, the place is in front of both. -/
def State.asking (s : State) (names : List String) : State :=
  let inner := if s.lib then none else s.groups.getLast?.map (·.size)
  s.loading fun l => {l with asks := l.asks ++ names.map (·,s.job.inputs.length,inner)}

def State.add (s : State) (path : String) : State := s.addInput (.file path s.flags)

/-- Loader settings of -z. -/
def keyword (s : State) (word : String) : ResultOf State := do
  let (name,value) := cut word
  let s := s.link fun j => {j with given := j.given ++ ["-z " ++ name]}
  if let some value := value then
    match name with
    | "max-page-size" =>
      let size ← numeral value
      unless 4096 ≤ size && size ≤ 2^30 && 2^size.log2 == size do invalid s!"invalid page size {size}"
      return s.loading ({· with pageSize := size})
    | "stack-size" =>
      let stack ← numeral value
      -- GNU ld reads a signed number.
      unless stack < 2^63 || s.job.options.flavor == some .lld do invalid s!"invalid stack size {stack}"
      return s.loading ({· with stack})
    | _ =>
      unless inertKeywordValues.contains name || inertKeywords.contains word do invalid s!"unknown keyword -z {word}"
      return s
  match word with
  | "now" => return s.loading ({· with now := true})
  | "lazy" => return s.loading ({· with now := false})
  | "relro" => return s.output' ({· with relro := true})
  | "norelro" => return s.output' ({· with relro := false})
  | "defs" => return s.undefined true
  | "undefs" => return s.undefined false
  | "origin" => return s.loader ({· with origin := true})
  | "nodelete" => return s.loader ({· with noDelete := true})
  | "nodlopen" => return s.loader ({· with noOpen := true})
  | "global" => return s.mark 0x2
  | "loadfltr" => return s.mark 0x10
  | "initfirst" => return s.mark 0x20
  | "interpose" => return s.mark 0x400
  | "nodefaultlib" => return s.mark 0x800
  | "nodump" => return s.mark 0x1000
  | "globalaudit" => return s.mark 0x1000000
  -- LLD warns and goes on.
  | "unique" | "nounique" => if s.job.options.flavor == some .lld then return s else return s.loading ({· with lone := word == "unique"})
  | "dynamic-undefined-weak" => return s.loading ({· with weakNull := false})
  | "nodynamic-undefined-weak" => return s.loading ({· with weakNull := true})
  | "retpolineplt" => return s.loading ({· with retpoline := true})
  | "nocopyreloc" => return s.loading ({· with copies := false})
  | "muldefs" => return s.loading ({· with multiple := true})
  -- GNU ld ignores the second.
  | "ibt" | "force-ibt" =>
    if word == "force-ibt" && s.job.options.flavor != some .lld then return s
    return s.loading fun l => {l with properties := l.properties ||| 1}
  | "shstk" => return s.loading fun l => {l with properties := l.properties ||| 2}
  | "pack-relative-relocs" => return s.link ({· with packRelative := some true})
  | "nopack-relative-relocs" => return s.link ({· with packRelative := some false})
  | "execstack" => return s.loading ({· with executableStack := true})
  | "noexecstack" => return s.loading ({· with executableStack := false})
  | _ =>
    unless inertKeywords.contains word do invalid s!"unknown keyword -z {word}"
    return s

private def unresolved (s : State) (method : String) : ResultOf State := do
  let set := fun (refuse «open» : Bool) => (s.undefined refuse).loading ({· with openLibraries := some «open»})
  match method with
  | "ignore-all" => return set false true
  | "report-all" => return set true false
  | "ignore-in-object-files" => return set false false
  | "ignore-in-shared-libs" => return set true true
  | _ => invalid s!"unknown --unresolved-symbols method {method}"

private def State.tag (s : State) (tag : Nat) (value : String) :=
  s.loading fun l => {l with tags := l.tags ++ [(tag,value)]}

/-- Choose the kind of output. In GNU ld, -r -no-pie makes an executable in the
form of -N, which is not supported. LLD keeps -r. -/
def State.choose (s : State) (k : Kind) : ResultOf State :=
  if s.job.finish.relocatable && s.job.options.flavor != some .lld then
    invalid "-r and options for another kind of output may not be used together"
  else pure {s.kind k with shared := s.shared || k == .shared}

/-- -r also only searches for archives, as -Bstatic does. -/
def State.partly (s : State) : ResultOf State :=
  if s.job.kind != .executable && s.job.options.flavor != some .lld then
    invalid "-r and options for another kind of output may not be used together"
  else pure {s.finishing ({· with relocatable := true}) with flags.static := true}

def emulations : List (String × Nat) :=
  [("elf_x86_64",62),("aarch64linux",183),("aarch64elf",183),("elf64lriscv",243),
   ("elf64lppc",21),("elf64loongarch",258),("elf32_x86_64",0x1003e),("elf_i386",3),
   ("armelf_linux_eabi",40),("elf64_s390",22),("m68kelf",4),("shlelf_linux",42),("shlelf",42),
   ("elf32ppclinux",20),("elf32ppc",20),("elf64_sparc",43)]

/-- The text for the note of the package. GNU ld only warns about the last one. -/
def State.described (s : State) (package : Option ByteArray) (x : String) : State :=
  let others := s.warnings.filter (!·.startsWith "--package-metadata=")
  {s.finishing ({· with package}) with
    warnings := others ++ if package.isNone && !x.isEmpty then [s!"--package-metadata={x} is no JSON object, ignoring it"] else []}

/-- Options without an argument, named without their leading dashes. -/
def nullary (name : String) : Option (State → ResultOf State) :=
  let flag := fun (f : State → State) => some fun s => pure (f s)
  match name with
  | "shared" | "Bshareable" => some (·.choose .shared)
  | "pie" | "pic-executable" => some (·.choose .pie)
  | "no-pie" | "nopie" | "no-pic-executable" => some (·.choose .executable)
  | "static-pie" => flag fun s => {s.kind .staticPie with flags.static := true}
  | "static" | "Bstatic" | "dn" | "non_shared" =>
    flag fun s => {s with flags.static := true, leading := s.leading || s.fresh}
  | "Bdynamic" | "dy" | "call_shared" => flag ({· with flags.static := false})
  | "trace" => flag (·.reports fun r => {r with trace := r.trace + 1})
  | "print-gc-sections" => flag (·.reports ({· with collected := true}))
  | "no-print-gc-sections" => flag (·.reports ({· with collected := false}))
  | "print-memory-usage" => flag (·.reports ({· with memory := true}))
  | "no-error-execstack" => flag (·.reports ({· with stackError := false}))
  | "warn-execstack" | "warn-execstack-objects" => flag (·.reports ({· with stackWarning := true}))
  | "no-warn-execstack" => flag (·.reports ({· with stackWarning := false}))
  | "no-error-rwx-segments" => flag (·.reports ({· with codeError := false}))
  | "warn-rwx-segments" => flag (·.reports ({· with codeWarning := true}))
  | "no-warn-rwx-segments" => flag (·.reports ({· with codeWarning := false}))
  | "cref" => flag (·.reports ({· with cross := true}))
  | "no-cref" => flag (·.reports ({· with cross := false}))
  -- Only GNU ld has these. The layout stage reads the last from the list of given options.
  | "error-execstack" => some fun s =>
    if s.job.options.flavor == some .lld then invalid "LLD has no option --error-execstack"
    else pure (s.reports ({· with stackError := true}))
  | "error-rwx-segments" => some fun s =>
    if s.job.options.flavor == some .lld then invalid "LLD has no option --error-rwx-segments"
    else pure (s.reports ({· with codeError := true}))
  | "default-symver" => some fun s =>
    if s.job.options.flavor == some .lld then invalid s!"LLD has no option --{name}" else pure s
  | "noinhibit-exec" => flag (·.missing ({· with force := true}))
  | "noinhibit_exec" => some fun s =>
    if s.job.options.flavor == some .lld then invalid "LLD has no option --noinhibit_exec" else pure (s.missing ({· with force := true}))
  -- Both also search only for archives. In LLD, -N wins over -n in any order.
  | "nmagic" => flag fun s => {s.packed (if s.job.loading.magic == .omagic && s.job.options.flavor == some .lld then .omagic else .nmagic) with
      flags.static := true}
  | "omagic" => flag fun s => {s.packed .omagic with flags.static := true}
  | "no-nmagic" => flag fun s => if s.job.loading.magic == .nmagic then s.packed .demand else s
  | "no-omagic" => flag fun s => if s.job.loading.magic == .omagic || s.job.options.flavor != some .lld then s.packed .demand else s
  | "no-dynamic-linker" => flag ({· with dynamicLinker := false})
  | "as-needed" => flag ({· with flags.asNeeded := true})
  | "no-as-needed" => flag ({· with flags.asNeeded := false})
  | "copy-dt-needed-entries" | "add-needed" => some fun s =>
    if s.job.options.flavor == some .lld then invalid "LLD has no option --copy-dt-needed-entries"
    else pure {s with flags.copyNeeded := true}
  | "no-copy-dt-needed-entries" | "no-add-needed" => flag ({· with flags.copyNeeded := false})
  | "whole-archive" => flag ({· with flags.whole := true})
  | "no-whole-archive" => flag ({· with flags.whole := false})
  | "push-state" => flag fun s => {s with saved := s.flags :: s.saved}
  | "pop-state" => some fun s => do
    let flags::saved := s.saved | invalid "--pop-state without --push-state"
    return {s with flags,saved}
  | "start-lib" => some fun s => do
    if s.lib then invalid "nested --start-lib"
    if !s.groups.isEmpty then invalid "--start-lib inside a group"
    return {s with groups := #[]::s.groups, lib := true}
  | "end-lib" => some fun s => do
    let xs::outer := s.groups | invalid "--end-lib without --start-lib"
    unless s.lib do invalid "--end-lib without --start-lib"
    let s := {s with groups := outer, lib := false}
    return if xs.isEmpty then s else s.addInput (.lib xs.toList)
  | "start-group" => some fun s => do
    if s.lib then invalid "--start-group after --start-lib"
    return {s with groups := #[]::s.groups}
  | "end-group" => some fun s => do
    if s.lib then invalid "--end-group after --start-lib"
    let xs::outer := s.groups | invalid "--end-group without --start-group"
    let s := {s with groups := outer}
    -- Build systems can leave a list empty. It has no search boundary.
    return if xs.isEmpty then s else s.addInput (.group xs.toList)
  | "fortran-common" => flag (·.options ({· with archiveMode := .fortran}))
  | "no-fortran-common" => flag (·.options ({· with archiveMode := .lazy}))
  | "eh-frame-hdr" => flag (·.link ({· with frameHeader := true}))
  | "no-eh-frame-hdr" => flag (·.link ({· with frameHeader := false}))
  | "nostdlib" => flag (·.link ({· with systemDirs := false}))
  | "fix-cortex-a53-843419" => flag (·.loading ({· with erratum843419 := true}))
  | "no-fix-cortex-a53-843419" => flag (·.loading ({· with erratum843419 := false}))
  | "gc-sections" => flag (·.link ({· with gc := true}))
  | "no-gc-sections" => flag (·.link ({· with gc := false}))
  | "optimize-layout" => flag (·.relaxation ({· with optimizeLayout := true}))
  | "extend-branches" => flag (·.relaxation ({· with extendBranches := true}))
  | "relax-gp" => flag (·.relaxation ({· with gp := some true}))
  | "no-relax-gp" => flag (·.relaxation ({· with gp := some false}))
  | "relax-fast" => flag (·.relaxation ({· with relax := some true, fast := true}))
  | "relax" => flag (·.relaxation ({· with relax := some true, fast := false}))
  | "no-relax" => flag (·.relaxation ({· with relax := some false, fast := false}))
  -- The code of our PLT for 32-bit PowerPC is always read-only.
  | "secure-plt" => flag id
  | "no-undefined" => flag (·.undefined true)
  | "allow-shlib-undefined" => flag (·.loading ({· with openLibraries := some true}))
  | "no-allow-shlib-undefined" => flag (·.loading ({· with openLibraries := some false}))
  | "undefined-version" => flag (·.loading ({· with strictVersions := false}))
  | "no-undefined-version" => flag (·.loading ({· with strictVersions := true}))
  | "export-dynamic" => flag (·.loading ({· with exportDynamic := true}))
  | "gc-keep-exported" => flag (·.loading ({· with keepExported := true}))
  | "no-export-dynamic" => flag (·.loading ({· with exportDynamic := false}))
  | "enable-new-dtags" => flag (·.output' ({· with newDtags := true}))
  | "disable-new-dtags" => flag (·.output' ({· with newDtags := false}))
  | "Bsymbolic" => flag (·.loading ({· with binding := .all, strongOnly := false}))
  | "Bsymbolic-functions" => flag (·.loading ({· with binding := .functions, strongOnly := false}))
  | "Bsymbolic-non-weak" => flag (·.loading ({· with binding := .all, strongOnly := true}))
  | "Bsymbolic-non-weak-functions" => flag (·.loading ({· with binding := .functions, strongOnly := true}))
  | "Bno-symbolic" => flag (·.loading ({· with binding := .ordinary}))
  -- A group has to define every name that it uses.
  | "Bgroup" => flag fun s => ((s.mark 0x4).undefined true).loading ({· with openLibraries := some false})
  | "dynamic-list-data" => flag fun s => (s.listed []).loading ({· with exportData := true})
  | "dynamic-list-cpp-new" => flag (·.listed ["_Znw*","_Zna*","_Zdl*","_Zda*"])
  | "dynamic-list-cpp-typeinfo" => flag (·.listed ["_ZTI*","_ZTS*"])
  | "warn-unresolved-symbols" => flag (·.missing ({· with report := true}))
  | "error-unresolved-symbols" => flag (·.missing ({· with report := false}))
  | "no-warnings" | "w" => flag (·.missing ({· with quiet := true}))
  | "fatal-warnings" => flag (·.missing ({· with fatal := true}))
  | "no-fatal-warnings" => flag (·.missing ({· with fatal := false}))
  | "allow-multiple-definition" => flag (·.loading ({· with multiple := true}))
  | "no-allow-multiple-definition" => flag (·.loading ({· with multiple := false}))
  | "gnu-unique" => flag (·.loading ({· with unique := true}))
  | "no-gnu-unique" => flag (·.loading ({· with unique := false}))
  | "relocatable" => some State.partly
  -- These change only -r. LLD ignores -d and lacks the other two.
  | "d" => flag fun s => s.finishing ({· with commons := s.job.options.flavor != some .lld})
  | "dc" | "dp" => some fun s =>
    if s.job.options.flavor == some .lld then invalid s!"LLD has no option -{name}"
    else pure (s.finishing ({· with commons := true}))
  | "Ur" => some fun s => if s.job.options.flavor == some .lld then invalid "LLD has no option -Ur" else s.partly
  | "force-group-allocation" => flag (·.finishing ({· with dissolve := true}))
  -- LLD has no script for -r that would name any section.
  | "unique" => flag fun s => s.finishing fun o =>
    if s.job.options.flavor == some .lld then {o with apart := ["*"]} else {o with orphans := true}
  | "strip-all" => flag (·.finishing ({· with strip := .all}))
  | "strip-debug" => flag (·.finishing ({· with strip := .debug}))
  | "discard-all" => flag (·.finishing ({· with discard := .all}))
  | "discard-locals" => flag (·.finishing ({· with discard := .temporaries}))
  | "discard-none" => flag (·.finishing ({· with discard := .nothing}))
  | "build-id" => flag (·.finishing ({· with buildId := some .sha1}))
  | "no-build-id" => flag (·.finishing ({· with buildId := none}))
  | "package-metadata" => some fun s => do
    if s.job.options.flavor == some .lld then invalid "--package-metadata needs =JSON in the same word"
    return s.described none ""
  | "emit-relocs" => flag (·.finishing ({· with emitRelocs := true}))
  | "print-map" => flag (·.finishing ({· with map := some "-"}))
  | "icf" => some fun _ => invalid "--icf needs =MODE in the same word"
  | "no-icf" => flag (·.finishing ({· with icf := none}))
  | "print-icf-sections" => flag (·.finishing ({· with printFolds := true}))
  | "no-print-icf-sections" => flag (·.finishing ({· with printFolds := false}))
  | _ => if inert.contains name then flag id else none

/-- Options whose argument is present only after "=". -/
def optionalValue := ["unique","build-id","icf","package-metadata","threads","color-diagnostics","sort-common","demangle","save-temps",
  "call-graph-profile-sort"]

/-- Options with an argument, given as the next word or after "=". -/
def valued (name : String) : Option (State → String → ResultOf State) :=
  if inertValue.contains name || optionalValue.contains name && !["unique","build-id","icf","package-metadata","sort-common","demangle"].contains name then some fun s _ => pure s else
  match name with
  -- These tune GNU ld, which still reads the numbers. A word after -G that is no number makes it stand for -shared, which is not supported.
  | "gpsize" | "max-cache-size" => some fun s x => do
    let _ ← numeral x
    return s
  | "hash-size" => some fun s x => do
    if (← numeral x) == 0 then invalid "--hash-size needs a number other than 0"
    return s
  | "flto-partition" => some fun s _ => pure s
  | "demangle" => some fun s x => do
    unless ["none","auto","gnu-v3","java","gnat","dlang","rust"].contains x do invalid s!"unknown demangling style {x}"
    return s
  | "output" => some fun s x => pure (s.link ({· with output := x}))
  | "repair" => some fun s x => pure {s with repair := some x}
  | "entry" => some fun s x => do
    let start ← symbol x
    return (s.options ({· with start})).link ({· with explicitEntry := true})
  | "undefined" => some fun s x => do
    let n ← symbol x
    return s.options fun o => {o with forced := o.forced ++ [n]}
  | "require-defined" => some fun s x => do
    let n ← symbol x
    return (s.options fun o => {o with forced := o.forced ++ [n]}).loading
      fun l => {l with required := l.required ++ [x]}
  | "defsym" => some fun s x => do
    let d ← definition x
    let s := s.loading fun l => {l with definitions := l.definitions ++ [d]}
    -- Static links refuse the other forms later.
    if d.target.isSome then return s.asking d.target.toList
    let a : Assignment := ⟨← symbol d.name,d.value.toNat,none⟩
    return s.options fun o => {o with definitions := o.definitions ++ [a]}
  | "unresolved-symbols" => some unresolved
  | "ignore-unresolved-symbol" => some fun s x => pure (s.missing fun m => {m with names := x::m.names})
  | "filter" => some fun s x =>
    -- GNU ld keeps the last one.
    let s := if s.job.options.flavor == some .lld then s else
      s.loading fun l => {l with tags := l.tags.filter (·.1 != 0x7fffffff)}
    pure (s.tag 0x7fffffff x)
  | "auxiliary" => some fun s x => pure (s.tag 0x7ffffffd x)
  | "audit" => some fun s x => pure (s.tag 0x6ffffefc x)
  | "depaudit" => some fun s x => pure (s.tag 0x6ffffefb x)
  | "image-base" => some fun s x => do
    -- GNU ld reads it like -Ttext-segment.
    let base ← if s.job.options.flavor == some .lld then numeral x else hexadecimal x
    return s.loading ({· with base})
  | "Ttext-segment" => some fun s x => do
    let base ← hexadecimal x
    return s.loading ({· with base})
  | "Tbss" | "Tdata" | "Ttext" => some fun s x => do
    let start ← hexadecimal x
    return s.loading fun l => {l with starts := ("." ++ (name.drop 1).toString,start)::l.starts}
  | "section-start" => some fun s x => do
    let [section_,start] := x.splitOn "=" | invalid "expected --section-start=NAME=ADDRESS"
    let start ← hexadecimal start
    -- In LLD, -Ttext and its relatives win.
    let own := s.job.options.flavor == some .lld && s.job.given.contains ("--T" ++ (section_.drop 1).toString)
    return if own then s else s.loading fun l => {l with starts := (section_,start)::l.starts}
  -- The scripts after -T would otherwise take these.
  | "Tldata-segment" | "Trodata-segment" => some fun _ _ => invalid s!"-{name} is not supported"
  | "architecture" => some fun s x => do
    unless ["elf64-x86-64","i386:x86-64","elf","default"].contains x do invalid s!"unsupported --{name}={x}"
    return s
  | "format" => some fun s x => do
    let own := if s.job.options.flavor == some .lld then "elf" else "elf64-x86-64"
    unless x == own || x == "default" do invalid s!"unsupported --{name}={x}"
    return s
  | "oformat" => some fun s x => do
    let other := if s.job.options.flavor == some .lld then "elf" else "default"
    unless x == "elf64-x86-64" || x == other do invalid s!"unsupported --{name}={x}"
    return s
  | "init" => some fun s x => pure (s.loading ({· with init := x}))
  | "fini" => some fun s x => pure (s.loading ({· with fini := x}))
  | "sysroot" => some fun s x => pure (s.link ({· with sysroot := if x == "/" then "" else x}))
  | "chroot" => some fun s x =>
    if s.job.options.flavor == some .lld then pure (s.link ({· with chroot := x})) else invalid "GNU ld has no option --chroot"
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
    pure {s.loading ({· with interpreter := some x}) with dynamicLinker := true, lifted := true}
  | "I" => some fun s x => pure {s.loading ({· with interpreter := some x}) with dynamicLinker := true}
  | "rpath-link" => some fun s x => pure (s.loading fun l => {l with nearby := l.nearby ++ [x]})
  | "soname" => some fun s x =>
    -- GNU ld warns about an empty name and keeps the previous one.
    pure (if x.isEmpty then if s.job.options.flavor == some .lld then s.loading ({· with soname := none}) else s
      else s.loading ({· with soname := some x}))
  | "just-symbols" => some fun s x =>
    let s := s.loading fun l => {l with rpaths := l.rpaths ++ [x]}
    -- In LLD, -R always names a directory.
    pure (if s.job.options.flavor == some .lld then s else {s with separate := s.separate ++ [x]})
  | "rpath" => some fun s x => pure (s.loading fun l => {l with rpaths := l.rpaths ++ [x]})
  | "version-script" => some fun s x => do
    if s.job.loading.versionScript.isSome then invalid "only one version script is supported"
    return s.loading ({· with versionScript := some x})
  | "dynamic-list" => some fun s x => pure (s.loading fun l => {l with lists := l.lists ++ [(x,true)]})
  | "export-dynamic-symbol-list" => some fun s x =>
    pure (s.loading fun l => {l with lists := l.lists ++ [(x,false)]})
  | "export-dynamic-symbol" => some fun s x => pure (s.loading fun l => {l with exports := l.exports ++ [x]})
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
    let id ← LinkFinish.readBuildId x
    return s.finishing ({· with buildId := id})
  | "package-metadata" => some fun s x => do
    let package ← if x.isEmpty then pure none else LinkFinish.readPackage (s.job.options.flavor == some .lld) x
    return s.described package x
  -- Any order will do.
  | "sort-common" => some fun s x => do
    unless ["ascending","descending"].contains x || s.job.options.flavor == some .lld do invalid s!"unknown order --sort-common={x}"
    return s
  | "compress-debug-sections" => some fun s x => do
    if x == "zstd" then return s.link fun j => {j with given := j.given ++ ["--compress-debug-sections=zstd"]}
    let compress ← LinkFinish.compression x
    return s.finishing ({· with compress})
  | "wrap" => some fun s x => do
    if x.isEmpty then invalid "empty name for --wrap"
    return s.finishing fun o => {o with wrap := o.wrap ++ [LinkEdit.ascii x]}
  | "exclude-libs" => some fun s x => do
    let names := (x.toList.splitOnP fun c => c == ',' || c == ':').filter (!·.isEmpty)
    return s.finishing fun o => {o with excludeLibs := o.excludeLibs ++ names.map String.ofList}
  | "Map" => some fun s x => do
    if x.isEmpty then invalid "missing file name for -Map"
    return s.finishing ({· with map := some x})
  | "icf" => some fun s x => do
    match x with
    | "none" => return s.finishing ({· with icf := none})
    | "safe" => return s.finishing ({· with icf := some false})
    | "all" => return s.finishing ({· with icf := some true})
    | _ => invalid "expected none, safe or all for --icf"
  | "keep-unique" => some fun s x => pure (s.finishing fun o => {o with keepUnique := o.keepUnique ++ [LinkEdit.ascii x]})
  | "retain-symbols-file" => some fun s x =>
    if s.job.options.flavor == some .lld then invalid "--retain-symbols-file is not supported in LLD's mode, where it hides names from the loader"
    else pure (s.finishing ({· with retain := some x}))
  | "version-exports-section" => some fun s x =>
    if s.job.options.flavor == some .lld then invalid "LLD has no option --version-exports-section"
    else pure (s.finishing ({· with exports := some x}))
  | "sort-section" => some fun s x => match x with
    | "name" => pure (s.loading ({· with order := some .name}))
    | "alignment" => pure (s.loading ({· with order := some .alignment}))
    | _ => invalid "expected name or alignment for --sort-section"
  | "undefined-glob" => some fun s x => pure (s.loading fun l => {l with globs := l.globs ++ [x]})
  | "trace-symbol" => some fun s x => pure (s.link fun j => {j with traced := j.traced ++ [x]})
  | "unique" => some fun s x =>
    if s.job.options.flavor == some .lld then invalid "in LLD, --unique takes no pattern"
    else pure (s.finishing fun o => {o with apart := o.apart ++ [x]})
  | "print-archive-stats" | "why-extract" => some fun s x => do
    if x.isEmpty then invalid s!"empty report path for --{name}"
    return s.reports fun r => if name == "why-extract" then {r with whyExtract := some x} else {r with archiveStats := some x}
  | "dependency-file" => some fun s x => pure (s.link ({· with dependencies := some x}))
  | _ => none

def short : List (Char × String) :=
  [('o',"output"),('e',"entry"),('u',"undefined"),('T',"script"),('L',"library-path"),
   ('l',"library"),('z',"z"),('m',"m"),('h',"soname"),('I',"I"),('R',"just-symbols"),
   ('f',"auxiliary"),('F',"filter"),('P',"depaudit"),('A',"architecture"),('b',"format"),('G',"gpsize"),('y',"trace-symbol")]

def shortNullary : List (String × String) :=
  [("-E","export-dynamic"),("-(","start-group"),("-)","end-group"),("-s","strip-all"),
   ("-S","strip-debug"),("-x","discard-all"),("-X","discard-locals"),
   ("-r","relocatable"),("-t","trace"),("-n","nmagic"),("-N","omagic"),("-i","relocatable"),("-q","emit-relocs"),("-M","print-map"),
   ("-d","d"),("-w","w"),("-v","v"),("-V","V"),("-g","g")]

/-- Names that need two dashes. With one, GNU ld reads -f ormat, -A rchitecture, -m ap-whole-files and -m ax-cache-size. -/
def twoDashes := ["format","architecture","map-whole-files","max-cache-size"]

/-- GNU ld would read these as -e xport-dynamic-symbol, -u ndefined-version and -n -o magic, which nobody means.
Bald refuses them, and so do we, like the names of other linkers and ports that start with a short option's letter. -/
def misread := ["export-dynamic-symbol","export-dynamic-symbol-list","undefined-version","undefined-glob","no-omagic","incremental",
  "library","library-path","large-address-aware","emit-stub-syms","enable-extra-pe-debug","execute-only","use-android-relr-tags","use-blx",
  "optimize-bb-jumps","opt-remarks-","opt-remarks-filename","opt-remarks-format","opt-remarks-hotness-threshold","opt-remarks-passes",
  "opt-remarks-with-hotness","help-all","help-hidden","filler","fix-arm1176","fix-cortex-a8","fix-stm32l4xx-629360","fix-v4bx",
  "fix-v4bx-interworking","forceinteg","base_file","basic-block-sections","be32","be8","branch-to-branch","bss-plt"]

/-- After one dash, GNU ld reads the first letter of this name as a short option with an attached argument. -/
def attaches (name : String) : Bool :=
  name.length < 2 || ["o","l","O"].any (name.startsWith ·) && !["orphan-handling","out-implib"].contains name || twoDashes.contains name

/-- A long name can follow one dash, unless its first letter attaches the rest. -/
def longName (arg : String) : Option String :=
  if arg.startsWith "--" then some (arg.drop 2).toString
  else if !arg.startsWith "-" || arg.length < 3 then none
  else
    let raw := (arg.drop 1).toString
    let name := (cut raw).1
    -- No option has a name with a dash in front.
    if misread.contains name then some arg
    else if attaches name then none
    else if (nullary name).isSome || (valued name).isSome then some raw else none

/-- GNU ld's long names that start with a letter which also is a short option with an argument. -/
def abbreviated : List String :=
  ["Tbss","Tdata","Tldata-segment","Trodata-segment","Ttext","Ttext-segment","build-id","eh-frame-hdr",
   "embedded-relocs","emit-relocs","enable-linker-version","enable-new-dtags","enable-non-contiguous-regions",
   "enable-non-contiguous-regions-warnings","end-group","entry","error-execstack","error-handling-script",
   "error-rwx-segments","error-unresolved-symbols","exclude-libs","export-dynamic","export-dynamic-symbol",
   "export-dynamic-symbol-list","fatal-warnings","filter","fini","fix-cortex-a53-835769",
   "fix-cortex-a53-843419","flto","flto-partition","force-exe-suffix","force-group-allocation","format",
   "fuse-ld","hash-size","hash-style","help","map-whole-files","max-cache-size","mri-script","orphan-handling","out-implib","undefined",
   "undefined-version","unique","unresolved-symbols"]

/-- GNU ld takes `-eh` for `--eh-frame-hdr`, not for the entry `h`. A shorter form of several names is an error. -/
def abbreviates (arg : String) : Bool :=
  (arg.toList[1]?).any ("euhmTfbo".toList.contains ·) && abbreviated.any (·.startsWith (cut (arg.drop 1).toString).1)

def apply (s : State) (name : String) (f : State → ResultOf State) : ResultOf State := do
  f (s.link fun j => {j with given := j.given ++ ["--" ++ name]})

def parse (s : State) : List String → ResultOf State
  | [] => do
    if !s.groups.isEmpty then invalid "--start-group without --end-group"
    return s
  | "--" :: rest => do
    if !s.groups.isEmpty then invalid "--start-group without --end-group"
    -- GNU ld ignores them, and lld has no such option.
    if !rest.isEmpty then invalid s!"words after --: {rest}"
    return s
  | arg :: rest => do
    if let some raw := longName arg then
      let (name,value) := cut raw
      if name.length < 2 then invalid s!"unknown option {arg}"
      if let some value := value then
        let some f := valued name | invalid s!"unknown option {arg}"
        return ← parse (← apply s name (f · value)) rest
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
    if arg.startsWith "-O" then
      let _ ← numeral (arg.drop 2).toString
      return ← parse s rest
    let some name := (arg.toList[1]?).bind (short.lookup ·) | invalid s!"unknown option {arg}"
    let some f := valued name | invalid s!"unknown option {arg}"
    if arg.length > 2 && abbreviates arg then invalid s!"{arg} can stand for a longer option"
    if arg.length > 2 then return ← parse (← apply s name (f · (arg.drop 2).toString)) rest
    let value::tail := rest | invalid s!"missing argument to {arg}"
    parse (← apply s name (f · value)) tail

#guard (parse {} ["a.o","--"]).isOk && !(parse {} ["a.o","--","b.o"]).isOk

/-- The rules that -shared leaves to another kind of output: undefined names are no errors, unless an option says so. -/
def Loading.open (l : Loading) : Loading :=
  {l with openLibraries := l.openLibraries.or (some true), missing := {l.missing with ignore := l.missing.ignore || !l.noUndefined}}

/-- In GNU ld, -w also hides errors, and the link goes on, as with --noinhibit-exec. Of several definitions the first one stays, and undefined names are zero.
Other errors that it hides are still errors here. -/
def Loading.hushed (l : Loading) : Loading := {l with multiple := true, missing := {l.missing with report := true}}

/-- Settle the output kind once every option has been read. A PIE
without an interpreter has to relocate itself. -/
def State.finish (s : State) : ResultOf State := do
  -- An entry point for indirect branches cannot return through a thunk.
  if s.job.loading.retpoline && s.job.loading.properties % 2 == 1 then invalid "-z ibt may not be used with -z retpolineplt"
  let finish ← s.job.finish.settle
  -- The last --chroot counts for all of these files.
  let below := ScriptSource.below s.job.chroot
  let s := s.loading fun l => {l with versionScript := l.versionScript.map below, lists := l.lists.map fun (path,only) => (below path,only)}
  -- Then GNU ld takes no shared library, even after -Bdynamic. In LLD, -static is about the inputs after it.
  let fixed := s.leading && s.dynamicLinker && !s.lifted && s.job.kind != .shared &&
    s.job.options.flavor != some .lld
  let left := s.shared && s.job.kind != .shared && s.job.options.flavor != some .lld
  let quiet := s.job.loading.missing.quiet && s.job.options.flavor != some .lld
  let s := s.link fun j => {j with
    finish, fixed, loading := if left then j.loading.open else j.loading
    given := j.given ++ (if finish.nameless then [namelessRecords] else []) ++ if left || quiet then ["--unresolved-symbols"] else []}
  let m := s.job.loading.missing
  -- No other message can become an error.
  let s := if quiet then s.loading Loading.hushed else if m.fatal && !m.quiet then s.missing ({· with report := false}) else s
  if s.job.finish.relocatable then
    unless s.job.kind == .executable do invalid "-r conflicts with -shared and -pie"
    return s
  if s.job.kind == .pie && !s.dynamicLinker then return s.kind .staticPie
  if s.job.kind == .executable && s.dynamicLinker && s.job.loading.interpreter.isSome then
    -- musl-gcc names a loader even for -static, which wins.
    return if s.job.given.contains "--static" then s else s.kind .dynamic
  return s

end LinkReference.Command
