import PeLinkExports
import PeLinkReserved

/-! The command line of a link, in the words of `ld` and `ld.lld` or in those
of `lld-link`. An option that would change the program and is not supported is
an error. Those that only affect speed or messages do nothing. -/
namespace PeLink.Link
open CoreLink

inductive Style where
  | gnu | microsoft
  deriving DecidableEq, Repr, Inhabited

inductive Operand where
  /-- A path. `whole` loads every member of a library. -/
  | file (path : String) (whole : Bool)
  /-- `-l`. With `archive` only a static library will do. -/
  | library (name : String) (archive whole : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Operands that stand for the ends of a group. No path is like them. -/
def opens : String := "(\n"
def closes : String := ")\n"

structure Job where
  style : Style
  /-- Go through libraries in GNU ld's way. -/
  bfd : Bool := false
  /-- The program is called as Microsoft's linker, not as LLD. -/
  visual : Bool := false
  /-- `lld-link` has the rules of LLD's MinGW driver. -/
  mingw : Bool := false
  /-- Without an option for it, `settle` takes that of the first object. -/
  machine : Option Machine := none
  out : Option String := none
  /-- In order. -/
  inputs : Array Operand := #[]
  /-- Directories to search, in order. -/
  searches : Array String := #[]
  entry : Option String := none
  /-- The image starts no code of its own, as a DLL may. -/
  entryless : Bool := false
  /-- The output is a DLL. -/
  library : Bool := false
  /-- What a DLL calls itself, if not by the name of the file. -/
  module : Option String := none
  /-- After all files are read, each has its ordinal and they are in order. -/
  exports : Array Offered := #[]
  /-- Export every definition. If this is not given, a DLL of MinGW does so when nothing else is exported. -/
  exportAll : Option Bool := none
  /-- What not to export then: names, and libraries. -/
  unexported : Array String := #[]
  privates : Array String := #[]
  /-- The libraries that the link has to take whole. `gatherWith` sets this. -/
  wholes : Array String := #[]
  /-- DLLs that are only loaded by the first call to them. -/
  delayed : Array String := #[]
  /-- Where to write the import library. -/
  importLibrary : Option String := none
  /-- `lld-link` writes one next to each DLL. -/
  noImportLibrary : Bool := false
  /-- Module definition files. -/
  definitions : Array String := #[]
  /-- IMAGE_SUBSYSTEM_*. -/
  subsystem : Option Nat := none
  version : Nat × Nat := (6,0)
  /-- That of the subsystem unless it is given. -/
  system : Option (Nat × Nat) := none
  image : Nat × Nat := (0,0)
  /-- Zero until `settle` chooses one, unless it is given. -/
  base : Nat := 0
  /-- Reserve, then commit. -/
  stack : Nat × Nat
  heap : Nat × Nat := (0x100000,0x1000)
  /-- GNU ld takes these from the command and not from a definition file. -/
  sized : Bool × Bool := (false,false)
  /-- LLD takes these parts of the stack size from a definition file, whatever objects say. -/
  filed : Bool × Bool := (false,false)
  /-- `ld.lld` got a number for some part of a version, and what it knows of the subsystem's. -/
  numbered : Bool := false
  spoken : Nat × Nat := (6,0)
  sectionAlign : Nat := 4096
  fileAlign : Nat := 512
  /-- IMAGE_DLLCHARACTERISTICS_*. The first setting is to run at any address,
  above 4 GiB too, without executable data, and on a terminal server. -/
  protections : Nat := 0x8160
  /-- List the exception handlers of an i386 program, so that Windows calls no others. -/
  safe : Bool
  /-- The image runs only at its own base. -/
  fixed : Bool := false
  /-- IMAGE_FILE_LARGE_ADDRESS_AWARE. Unless told otherwise, only 64-bit images have it. -/
  large : Option Bool := none
  /-- Leave out COMDAT sections that nothing needs. -/
  collect : Bool
  /-- Keep DWARF sections. -/
  debug : Bool
  /-- Write a table of COFF symbols. Backtraces use it without DWARF. -/
  symbols : Bool := false
  /-- Names that must be defined. -/
  roots : Array String := #[]
  /-- Output sections to rename. -/
  merges : Array (String × String) := #[]
  /-- Libraries that object files or `/defaultlib` ask for. -/
  defaults : Array String := #[]
  /-- Those to ignore. `none` stands for all of them. -/
  banned : Array (Option String) := #[]
  /-- Whether an i386 function can be found by the name of another calling convention. -/
  conventions : Bool := true
  /-- Export i386 functions without the size of their arguments. -/
  killAt : Bool := false
  /-- What a name means if nothing defines it. -/
  alternates : Array (String × String) := #[]
  /-- Use data of DLLs that no file defines. -/
  automatic : Bool := false
  /-- Let the runtime correct such uses. -/
  corrects : Bool := true
  /-- Log2 of the alignment of tentative storage. -/
  alignments : Array (String × Nat) := #[]
  /-- Values that every object file has to agree on. -/
  agreed : Array (String × String) := #[]
  /-- What the user should know about a link that succeeds. -/
  warnings : Array String := #[]
  deriving Repr, Inhabited

def Style.job : Style → Job
  | .gnu => { style := .gnu, stack := (0x200000,0x1000), collect := false, debug := true, symbols := true, safe := false, automatic := true }
  | .microsoft => { style := .microsoft, stack := (0x100000,0x1000), collect := true, debug := false, safe := true }

/-- Which of several weak definitions counts. -/
def Job.weaks (j : Job) : WeakRule :=
  match j.style with
  | .gnu => if j.bfd then .first else .defined
  | .microsoft => if j.visual then .alias else if j.mingw then .defined else .single

def digitOf (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat-48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat-87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat-55) else none

def inBase (b : Nat) (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
    cs.foldlM (fun n c => (digitOf c).bind fun d => if d < b then some (n*b+d) else none) 0

/-- As in C, with a prefix for hexadecimal and octal numbers. -/
def number (s : String) : Result Nat :=
  let read := match s.toList with
    | '0'::'x'::cs | '0'::'X'::cs => inBase 16 cs
    | '0'::c::cs => inBase 8 (c::cs)
    | cs => inBase 10 cs
  match read with
  | some n => .ok n
  | none => .error s!"invalid number {s}"

/-- The parts of a word between a character. -/
def fields (s : String) (c : Char) : List String := (s.toList.splitOn c).map String.ofList

/-- `RESERVE[,COMMIT]`. -/
def readSizes (old : Nat × Nat) (s : String) : Result (Nat × Nat) := do
  match fields s ',' with
  | [a] => return (← number a,old.2)
  | [a,b] => return (← number a,← number b)
  | _ => throw s!"invalid sizes {s}"

/-- `MAJOR[.MINOR]`. -/
def release (s : String) : Result (Nat × Nat) := do
  let part := fun s => match inBase 10 s.toList with
    | some n => if n < 65536 then .ok n else .error s!"invalid version {s}"
    | none => .error s!"invalid version {s}"
  match fields s '.' with
  | [a] => return (← part a,0)
  | [a,b] => return (← part a,← part b)
  | _ => throw s!"invalid version {s}"

def subsystems : List (String × Nat) :=
  [("native",1),("windows",2),("console",3),("posix",7)]

namespace Job

def withFlag (j : Job) (flag : Nat) (on : Bool) : Job :=
  {j with protections := if on then j.protections ||| flag else j.protections - (j.protections &&& flag)}

/-- `NAME[SEPARATOR VERSION]`. GNU ld also takes a number, but no other case. -/
def setSubsystem (j : Job) (s : String) (separator : Char) : Result Job := do
  let name::rest := fields s separator | throw s!"invalid subsystem {s}"
  let known := if j.bfd then subsystems.lookup name <|> (inBase 10 name.toList).filter fun n => subsystems.any (·.2 == n)
    else subsystems.lookup name.toLower
  let some n := known
    | throw s!"unsupported subsystem {name}"
  let j := {j with subsystem := some n}
  match rest with
  | [] => return j
  | [version] => return {j with version := ← release version}
  | _ => throw s!"invalid subsystem {s}"

def checkBase (n : Nat) : Result Nat := do
  require (65536 ∣ n && 0 < n && n < 2^47) s!"unsupported image base {n}"
  return n

/-- The base that a definition file gives comes first, unless it is zero. -/
def rebase (old : Nat) : Option Nat → Result Nat
  | some n => if n == 0 then .ok old else checkBase n
  | none => .ok old

def setBase (j : Job) (s : String) : Result Job := do
  return {j with base := ← checkBase (← number s)}

/-- The machine that the output is for, once `settle` knows it. -/
def target (j : Job) : Machine := j.machine.getD .x64

/-- Fill in what depends on the machine. -/
def settle (j : Job) (m : Machine) : Result Job := do
  let wide := m.width == 8
  let limit := 2^(8*m.width-1)
  require (max j.stack.1 j.stack.2 < limit && max j.heap.1 j.heap.2 < limit) "too much stack or heap"
  require (j.base < 2^(8*m.width)) s!"unsupported image base {j.base}"
  -- Addresses above 4 GiB are only for 64-bit programs.
  let j := if wide then j else j.withFlag 0x20 false
  let base := if j.base != 0 then j.base else match wide, j.library with
    | true, true => 0x180000000
    | true, false => 0x140000000
    | false, true => 0x10000000
    | false, false => 0x400000
  return { j with machine := some m, base
                  exports := j.exports.map (·.decorate m (j.style == .gnu) false) }

/-- A number that has to be a power of two in a range. -/
def power (what s : String) (low high : Nat) : Result Nat := do
  let n ← number s
  require (low ≤ n && n ≤ high && 2^n.log2 == n) s!"unsupported {what} {s}"
  return n

end Job

/-! ### GNU style -/

def Job.addDelayed (j : Job) (library : String) : Job :=
  if j.delayed.any (·.toLower == library.toLower) then j else {j with delayed := j.delayed.push library}

/-- An operand that is a definition file is not linked. GNU ld reads all of them, and LLD the last. -/
def addFile (j : Job) (path : String) (whole : Bool) : Job :=
  if path.toLower.endsWith ".def" then {j with definitions := if j.bfd then j.definitions.push path else #[path]}
  else {j with inputs := j.inputs.push (.file path whole)}

/-- `ld.lld` starts again from 6.0 for each subsystem, but once some part of a version is given alone, each has its last value. -/
def Job.saySubsystem (j : Job) (value : String) : Result Job := do
  if j.bfd then j.setSubsystem value ':' else
  let k ← {j with version := (6,0)}.setSubsystem value ':'
  let spoken := match (value.splitOn ":").drop 1 with
    | [] => j.spoken
    | v::_ => (k.version.1,if (v.splitOn ".").length > 1 then k.version.2 else j.spoken.2)
  return if j.numbered then {k with version := spoken, spoken} else {k with spoken}

def Job.sayVersion (j : Job) (part : Nat × Nat → Nat × Nat) : Job :=
  if j.bfd then {j with version := part j.version} else
    let v := part j.spoken
    {j with version := v, spoken := v, numbered := true}

/-- What `-Bstatic` and `--whole-archive` set for the operands after them. -/
structure Mode where
  archive : Bool := false
  whole : Bool := false
  /-- What `--push-state` saved, as pairs of these. -/
  saved : List (Bool × Bool) := []

private def harmless : List String :=
  ["as-needed","no-as-needed",
   -- The base of a DLL that names none.
   "enable-auto-image-base","disable-auto-image-base","insert-timestamp","demangle","no-demangle","verbose",
   "no-insert-timestamp","no-build-id","color-diagnostics","no-color-diagnostics","fatal-warnings","no-fatal-warnings",
   "no-warnings","w","warn-duplicate-exports","no-allow-shlib-undefined",
   "allow-shlib-undefined","warn-common","no-dynamic-linker","no-undefined","g",
   "enable-auto-image-base","disable-auto-image-base","stats","no-map-whole-files","export-dynamic-symbol","O","O0","O1","O2","O3"]

/-- Harmless too, but with a value. -/
private def harmlessValues : List String :=
  ["plugin","plugin-opt","threads","color-diagnostics","thinlto-cache-dir","thinlto-jobs","error-limit"]

private def gnuFlag (j : Job) (mode : Mode) (name : String) : Option (Job × Mode) :=
  let j? := match name with
    | "s" | "strip-all" => some {j with debug := false, symbols := false}
    | "S" | "strip-debug" => some {j with debug := false}
    | "gc-sections" => some {j with collect := true}
    | "no-gc-sections" => some {j with collect := false}
    -- For GNU ld each of relocations, a dynamic base and high entropy needs the one before.
    | "enable-reloc-section" => some {j with fixed := false}
    | "dynamicbase" => some (if j.bfd then {j.withFlag 0x40 true with fixed := false} else j.withFlag 0x40 true)
    | "disable-dynamicbase" | "no-dynamicbase" => some (if j.bfd then (j.withFlag 0x40 false).withFlag 0x20 false else j.withFlag 0x40 false)
    | "high-entropy-va" => some (if j.bfd then {(j.withFlag 0x20 true).withFlag 0x40 true with fixed := false} else j.withFlag 0x20 true)
    | "disable-high-entropy-va" | "no-high-entropy-va" => some (j.withFlag 0x20 false)
    | "nxcompat" => some (j.withFlag 0x100 true)
    | "disable-nxcompat" | "no-nxcompat" => some (j.withFlag 0x100 false)
    | "tsaware" => some (j.withFlag 0x8000 true)
    | "disable-tsaware" | "no-tsaware" => some (j.withFlag 0x8000 false)
    -- LLD does not know these two, nor `--disable-large-address-aware`.
    | "no-isolation" => if j.bfd then some (j.withFlag 0x200 true) else none
    | "no-seh" => some (j.withFlag 0x400 true)
    | "no-bind" => if j.bfd then some (j.withFlag 0x800 true) else none
    | "large-address-aware" => some {j with large := some true}
    | "disable-large-address-aware" => if !j.bfd then none else some {j with large := some false}
    | "kill-at" | "k" => some {j with killAt := true}
    | "enable-stdcall-fixup" => some {j with conventions := true}
    | "disable-stdcall-fixup" => some {j with conventions := false}
    | "enable-auto-import" => some {j with automatic := true}
    | "disable-auto-import" => some {j with automatic := false}
    | "enable-runtime-pseudo-reloc" | "enable-runtime-pseudo-reloc-v2" => some {j with corrects := true}
    | "disable-runtime-pseudo-reloc" => some {j with corrects := false}
    | "shared" | "Bshareable" | "dll" => some {j with library := true}
    | "export-all-symbols" => some {j with exportAll := some true}
    -- LLD can always go back to a library.
    | "(" | "start-group" => some (if j.bfd then {j with inputs := j.inputs.push (.file opens false)} else j)
    | ")" | "end-group" => some (if j.bfd then {j with inputs := j.inputs.push (.file closes false)} else j)
    | "exclude-all-symbols" => some {j with exportAll := some false}
    | "disable-reloc-section" => some (if j.bfd then {(j.withFlag 0x40 false).withFlag 0x20 false with fixed := true} else {j with fixed := true})
    | _ => if harmless.contains name then some j else none
  match j?, name with
  | some j, _ => some (j,mode)
  | none, "Bstatic" | none, "static" | none, "dn" | none, "non_shared" => some (j,{mode with archive := true})
  | none, "Bdynamic" | none, "dy" | none, "call_shared" => some (j,{mode with archive := false})
  | none, "whole-archive" => some (j,{mode with whole := true})
  | none, "no-whole-archive" => some (j,{mode with whole := false})
  | none, "push-state" => some (j,{mode with saved := (mode.archive,mode.whole) :: mode.saved})
  | none, "pop-state" => match mode.saved with
    | (archive,whole)::saved => some (j,{archive, whole, saved})
    | [] => none
  | none, _ => none

private def gnuValue (j : Job) (mode : Mode) (name value : String) : Option (Result Job) :=
  match name with
  | "o" | "output" => some (.ok {j with out := some value})
  | "L" | "library-path" => some (.ok {j with searches := j.searches.push value})
  | "l" | "library" => some (.ok {j with inputs := j.inputs.push (.library value mode.archive mode.whole)})
  | "e" | "entry" => some (.ok {j with entry := some (named value)})
  | "u" | "undefined" | "require-defined" => some (.ok {j with roots := j.roots.push (named value)})
  | "m" => some <| match value with
    | "i386pep" => .ok {j with machine := some .x64}
    | "i386pe" => .ok {j with machine := some .i386}
    | "arm64pe" => .ok {j with machine := some .arm64}
    | _ => .error s!"unsupported machine {value}"
  | "subsystem" => some (j.saySubsystem value)
  | "image-base" => some (j.setBase value)
  | "delayload" => some (.ok (j.addDelayed value))
  | "out-implib" => some (.ok {j with importLibrary := some value})
  | "exclude-symbols" => some (.ok {j with unexported := j.unexported ++ (listItems j.bfd value).toArray.map named})
  | "exclude-libs" => if !j.bfd then none else some (.ok {j with privates := j.privates ++ listItems true value})
  -- Without a commit size, GNU ld keeps the one it had.
  | "stack" => some do return {j with stack := ← readSizes (if j.bfd then j.stack else (0,0x1000)) value, sized := (true,j.sized.2)}
  | "heap" => some do return {j with heap := ← readSizes (if j.bfd then j.heap else (0,0x1000)) value, sized := (j.sized.1,true)}
  | "section-alignment" => some do return {j with sectionAlign := ← Job.power "section alignment" value 4096 (2^20)}
  | "file-alignment" => some do return {j with fileAlign := ← Job.power "file alignment" value 512 4096}
  | "major-subsystem-version" => some do let n ← number value; return j.sayVersion fun v => (n,v.2)
  | "minor-subsystem-version" => some do let n ← number value; return j.sayVersion fun v => (v.1,n)
  | "major-os-version" => some do let n ← number value; return {j.sayVersion id with system := some (n,(j.system.getD j.version).2)}
  | "minor-os-version" => some do let n ← number value; return {j.sayVersion id with system := some ((j.system.getD j.version).1,n)}
  | "major-image-version" => some do return {j with image := (← number value,j.image.2)}
  | "minor-image-version" => some do return {j with image := (j.image.1,← number value)}
  | "icf" => some (if value == "none" then .ok j else .error "unsupported option --icf")
  | "build-id" => some (if value == "none" then .ok j else .error "unsupported option --build-id")
  | _ => if harmlessValues.contains name then some (.ok j) else none

/-- A letter whose value can follow at once, as in `-lm`. -/
private def attached (c : Char) : Bool := "LleumO".toList.contains c

def parseGnu (j : Job) (mode : Mode) : List String → Result Job
  | [] => .ok j
  | arg::rest => do
    if !arg.startsWith "-" || arg == "-" then
      return ← parseGnu (addFile j arg mode.whole) mode rest
    let long := arg.startsWith "--"
    let name := (arg.drop (if long then 2 else 1)).toString
    if let some (j,mode) := gnuFlag j mode name then return ← parseGnu j mode rest
    -- `--name=value`, `-name=value`, `--name value`, `-name value` or `-nVALUE`.
    match name.splitOn "=" with
    | key::v::vs =>
      if let some r := gnuValue j mode key ("=".intercalate (v::vs)) then return ← parseGnu (← r) mode rest
    | _ =>
      match rest with
      | value::rest => if let some r := gnuValue j mode name value then return ← parseGnu (← r) mode rest
      | [] => if (gnuValue j mode name "").isSome then throw s!"option {arg} needs a value"
    match name.toList with
    | c::cs =>
      if !long && attached c && !cs.isEmpty then
        if let some r := gnuValue j mode c.toString (String.ofList cs) then return ← parseGnu (← r) mode rest
    | [] => pure ()
    throw s!"unsupported option {arg}"

/-! ### Microsoft style -/

/-- `/name:value` or `-name:value`, with the name in lower case. Other text has no name, and is all value. -/
def splitOption (arg : String) : String × Option String :=
  match arg.toList with
  | [] => ("",none)
  | c::cs =>
    if c == '/' || c == '-' then
      let (name,rest) := cs.span (· != ':')
      ((String.ofList name).toLower,match rest with
        | [] => none
        | _::value => some (String.ofList value))
    else ("",some arg)

/-- Each with its bit, and whether the option sets the bit or clears it. -/
def switches : List (String × Nat × Bool) :=
  [("dynamicbase",0x40,true),("highentropyva",0x20,true),("nxcompat",0x100,true),("tsaware",0x8000,true),("allowbind",0x800,false),
   ("allowisolation",0x200,false)]

/-- Options without effect on the program. The first list has no effect
with any value, and the second only with these. -/
def silent : List String :=
  ["nologo","ignore","verbose","incremental","pdb","pdbaltpath","natvis","timestamp","brepro","threads","errorlimit",
   "wx","lldignoreenv","editandcontinue","throwingnew","guardsym","demangle","time","ltcg","opt:lbr"]
/-- Only i386 has the table that `/safeseh` is about. -/
def silentAlone : List String := ["safeseh"]
def silentWith : List (String × String) :=
  [("debug","none"),("manifest","no"),("guard","no"),("cetcompat","no"),("integritycheck","no"),
   ("profile","no"),("release","no")]

/-- `A=B`. -/
private def equation (arg value : String) : Result (String × String) :=
  match value.splitOn "=" with
  | [a,b] => if a.isEmpty || b.isEmpty then .error s!"invalid option {arg}" else .ok (a,b)
  | _ => .error s!"invalid option {arg}"

/-- `/name` or `/name:no`. -/
def choice : Option String → Option Bool
  | none => some true
  | some v => if v.toLower == "no" then some false else none

/-- The options that set a field of the headers. -/
def headerNames : List String :=
  ["machine","subsystem","version","base","stack","heap","align","filealign","noseh","fixed","largeaddressaware","dynamicbase",
   "highentropyva","nxcompat","tsaware","allowbind","allowisolation"]

/-- One of these, with its name in lower case. -/
def headerOption (j : Job) (name : String) (value : Option String) : Option (Result Job) :=
  match name, value with
  | "machine", some v => some <| match v.toLower with
      | "x64" | "amd64" => .ok {j with machine := some .x64}
      | "x86" | "i386" => .ok {j with machine := some .i386}
      | "arm64" => .ok {j with machine := some .arm64}
      | _ => .error s!"unsupported machine {v}"
  | "subsystem", some v => some (j.setSubsystem v ',')
  | "version", some v => some do return {j with image := ← release v}
  | "base", some v => some (j.setBase v)
  | "stack", some v => some do return {j with stack := ← readSizes j.stack v}
  | "heap", some v => some do return {j with heap := ← readSizes j.heap v}
  | "align", some v => some do return {j with sectionAlign := ← Job.power "section alignment" v 4096 (2^20)}
  | "filealign", some v => some do return {j with fileAlign := ← Job.power "file alignment" v 512 4096}
  | "noseh", none => some (.ok (j.withFlag 0x400 true))
  | "fixed", v => (choice v).map fun on => .ok {j with fixed := on}
  | "largeaddressaware", v => (choice v).map fun on => .ok {j with large := some on}
  | name, v => (switches.lookup name).bind fun (flag,sets) => (choice v).map fun on => .ok (j.withFlag flag (on == sets))

/-- One option, from the command line or from an object file. None if it is unknown. -/
def microsoft (j : Job) (arg : String) : Option (Result Job) :=
  let (name,value) := splitOption arg
  if headerNames.contains name then headerOption j name value else
  match name, if ["debug","safeseh"].contains name then value.map String.toLower else value with
  | "out", some v => some (.ok {j with out := some v})
  | "libpath", some v => some (.ok {j with searches := j.searches.push v})
  | "entry", some v => some (.ok {j with entry := some (named v)})
  | "include", some v => some (.ok {j with roots := j.roots.push (named v)})
  | "dll", none => some (.ok {j with library := true})
  | "noentry", none => some (.ok {j with entryless := true})
  | "export", some v => some do return {j with exports := addExport j.exports (← Offered.parse (named v))}
  | "exclude-symbols", some v => some (.ok {j with unexported := j.unexported ++ (listItems j.bfd v).toArray.map named})
  | "def", some v => some (.ok {j with definitions := #[v]})
  | "delayload", some v => some (.ok (j.addDelayed v))
  | "implib", some v => some (.ok {j with importLibrary := some v})
  | "noimplib", none => some (.ok {j with noImportLibrary := true})
  | "osversion", some v => some do return {j with system := some (← release v)}
  | "opt", some v => some <| (v.toLower.splitOn ",").foldlM (fun j w => match w with
      | "ref" => .ok {j with collect := true}
      | "noref" => .ok {j with collect := false}
      -- Merging equal functions is only allowed, and never done.
      | "icf" | "noicf" | "safeicf" | "lbr" | "nolbr" => .ok j
      | _ => if w.startsWith "icf=" || w.startsWith "lldlto=" then .ok j else .error s!"unsupported option {arg}") j
  | "safeseh", none => some (.ok {j with safe := true})
  | "safeseh", some "no" => some (.ok {j with safe := false})
  | "debug", some "dwarf" => some (.ok {j with debug := true, symbols := true})
  | "debug", none | "debug", some "full" | "debug", some "fastlink" | "debug", some "ghash" | "debug", some "noghash" =>
    some (.ok {j with warnings := j.warnings.push "PDB files are not supported, so none is written"})
  | "debug", some "symtab" => some (.ok {j with symbols := true})
  | "nodefaultlib", none => some (.ok {j with banned := j.banned.push none})
  | "nodefaultlib", some v => some (.ok {j with banned := j.banned.push (some v)})
  | "defaultlib", some v => some (.ok {j with defaults := j.defaults.push v})
  | "wholearchive", none => some (.ok {j with inputs := j.inputs.push (.file "" true)})
  | "wholearchive", some v => some (.ok {j with inputs := j.inputs.push (.file v true)})
  | "alternatename", some v => some do
    let (a,b) ← equation arg v
    return {j with alternates := j.alternates.push (named a,named b)}
  | "merge", some v => some do
    let (a,b) ← equation arg v
    return {j with merges := j.merges.push (named a,named b)}
  | "failifmismatch", some v => some do
    let (a,b) ← equation arg v
    match j.agreed.find? (·.1 == a) with
    | some (_,c) => if b == c then return j else throw s!"object files disagree on {a}: {b} and {c}"
    | none => return {j with agreed := j.agreed.push (a,b)}
  | "aligncomm", some v => some do
    match v.splitOn "," with
    | [a,b] => return {j with alignments := j.alignments.push (named a,← number b)}
    | _ => throw s!"invalid option {arg}"
  | _, _ =>
    if silent.contains name || value.isNone && silentAlone.contains name || value.any fun v => silentWith.contains (name,v.toLower) then some (.ok j) else none

/-- On the command line only the last of these counts, and what it leaves out has its default. -/
def Job.restart (j : Job) (name : String) : Job :=
  match name with
  | "subsystem" => {j with version := j.style.job.version}
  | "stack" => {j with stack := (j.stack.1,j.style.job.stack.2)}
  | "heap" => {j with heap := (j.heap.1,j.style.job.heap.2)}
  | _ => j

def parseMicrosoft (j : Job) (args : List String) : Result Job := do
  -- As in LLD, unused sections stay by default in a link for debugging.
  let j := {j with collect := j.collect && !args.any fun arg =>
    (arg.startsWith "/" || arg.startsWith "-") && match splitOption arg with
      | ("debug",v) => (v.map String.toLower) != some "none"
      | _ => false}
  let j ← args.foldlM (fun j arg => do
    let file := {j with inputs := j.inputs.push (.file arg false)}
    if arg.startsWith "/" || arg.startsWith "-" then
      match microsoft (j.restart (splitOption arg).1) arg with
      | some r => r
      -- An absolute path on Unix also starts with a slash.
      | none =>
        if arg.startsWith "/" && (splitOption arg).1.contains '/' then return file
        throw s!"unsupported option {arg}"
    else return file) j
  -- A bare `/wholearchive` means every library.
  if j.inputs.contains (.file "" true) then
    return {j with inputs := (j.inputs.filter (· != .file "" true)).map fun
      | .file p _ => .file p true
      | o => o}
  return j

/-- Check a job once definition files have added to it. -/
def finish (j : Job) : Result Job := do
  require (j.library || !j.entryless) "a program needs an entry point"
  require (j.stack.2 ≤ j.stack.1 && j.heap.2 ≤ j.heap.1) "more stack or heap is committed than reserved"
  require ([j.version,j.system.getD j.version,j.image].all fun v => v.1 < 65536 && v.2 < 65536) "invalid version"
  require (!j.inputs.isEmpty) "no input files"
  return if j.fixed then j.withFlag 0x40 false else j

def parse (style : Style) (args : List String) (bfd visual : Bool := false) : Result Job :=
  match style with
  | .gnu => parseGnu {style.job with bfd} {} args
  | .microsoft => parseMicrosoft {style.job with visual} args

/-- Where the output goes. -/
def Job.output (j : Job) : String := j.out.getD <| match j.style, (j.inputs[0]? : Option Operand) with
  | .microsoft, some (Operand.file path _) =>
    ((System.FilePath.mk path).withExtension (if j.library then "dll" else "exe")).toString
  | _, _ => "a.exe"

/-- What the command line asks for comes before a definition file, but for the base. LLD also takes each size and part of the
version from the file unless it is zero. For GNU ld the sizes of the command stand, and VERSION means nothing. Only there LIBRARY makes a DLL. -/
def define (j : Job) (d : Definition) : Result Job := do
  if j.bfd then for e in d.exports do gnuTarget (e.forward.getD "")
  let nonzero := fun (old new : Nat) => if new == 0 then old else new
  let sizes := fun (old : Nat × Nat) (given : Bool) (new : Option (Nat × Option Nat)) => match new with
    | none => old
    | some (r,c) => if j.bfd then (if given then old else (r,c.getD old.2)) else (nonzero old.1 r,nonzero old.2 (c.getD 0))
  let base ← Job.rebase j.base d.base
  return {j with
    filed := if j.bfd then j.filed else match d.stack with
      | some (r,c) => (r != 0,c.any (· != 0))
      | none => j.filed
    base, module := j.module <|> d.name, out := j.out <|> d.name, library := j.library || j.bfd && d.library
    exports := d.exports.foldl addExport j.exports, stack := sizes j.stack j.sized.1 d.stack, heap := sizes j.heap j.sized.2 d.heap
    image := if j.bfd then j.image else match d.version with
      | some v => (nonzero j.image.1 v.1,nonzero j.image.2 v.2)
      | none => j.image }

/-- One option of a `.drectve` section. MinGW compilers write these too. -/
def directive (j : Job) (arg : String) : Result Job := do
  let (name,value) := splitOption arg
  -- The files chosen already contain what `/include` names.
  if name == "include" then return j
  require (name != "nodefaultlib" || value.isSome) "/nodefaultlib is not allowed in .drectve"
  if let ("export",some v) := (name,value) then do
    let v ← if j.bfd then gnuDirective v else pure v
    let e ← Offered.parse v
    return {j with exports := addExport j.exports {e.decorate j.target (j.style == .gnu) true with directive := true}}
  match microsoft j arg with
  | some r =>
    -- The command line comes first, except for the subsystem and the stack.
    let k ← r
    return {k with
      out := j.out, entry := j.entry <|> k.entry
      stack := (if j.filed.1 then j.stack.1 else k.stack.1,if j.filed.2 then j.stack.2 else k.stack.2)
      machine := j.machine, inputs := j.inputs, searches := j.searches }
  | none => throw s!"unsupported directive {name}{(value.map (":" ++ ·)).getD ""}"

end PeLink.Link
