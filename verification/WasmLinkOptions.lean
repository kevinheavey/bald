import WasmLinkMeaningResolve
import CoreLinkCommand
import WasmLinkRead

/-! The command line of `wasm-ld`. Options that change neither the program
nor what `Preserves` says of it are accepted and dropped. Any other option
that the linker lacks is an error. -/
namespace WasmLink
open CoreLink

/-- An input as the command line gives it. -/
inductive Named where
  /-- `dynamic` is the last `-Bdynamic` or `-Bstatic`. The first lets a link use shared libraries. -/
  | file (path : String) (whole : Bool) (dynamic : Option Bool)
  | library (name : String) (whole : Bool) (dynamic : Option Bool)
  /-- A `--start-lib` file, which acts like an archive member. -/
  | member (path : String)
  deriving Repr, Inhabited

inductive Strip where
  | nothing | debug | all
  deriving DecidableEq, Repr, Inhabited

inductive BuildId where
  /-- A hash of the module. -/
  | hash
  | bytes (b : List UInt8)
  deriving Repr, Inhabited

structure Settings where
  options : Meaning.Options := {}
  inputs : List Named := []
  directories : List String := []
  output : String := "a.out"
  /-- Whether `--allow-undefined` was given, which also covers data. Then
  `--import-undefined` alone has no effect. -/
  ignoreUndefined : Bool := false
  /-- Module and name of an imported memory. -/
  importMemory : Option (String × String) := none
  /-- The last `--export-memory`. Without it, memory is exported unless it is imported. -/
  exportMemory : Option String := none
  importTable : Bool := false
  exportTable : Bool := false
  growableTable : Bool := false
  initialMemory : Option Nat := none
  initialHeap : Nat := 0
  maxMemory : Option Nat := none
  growableMemory : Bool := true
  stackFirst : Bool := true
  globalBase : Option Nat := none
  tableBase : Nat := 1
  mergeSegments : Bool := true
  relocatable : Bool := false
  shared : Bool := false
  pie : Bool := false
  /-- Whether shared libraries have to use the types that files declare. -/
  checkLibraries : Bool := true
  dynamicInputs : Option Bool := none
  /-- Where a loader looks for libraries. -/
  runpaths : List String := []
  /-- What the module calls itself. -/
  soname : Option String := none
  strip : Strip := .nothing
  keepSections : List String := []
  compress : Bool := false
  checkFeatures : Bool := true
  features : Option (List String) := none
  extraFeatures : List String := []
  buildId : Option BuildId := none
  fatalWarnings : Bool := false
  whole : Bool := false
  lib : Bool := false
  /-- The names of all options that were given. -/
  given : List String := []
  deriving Inhabited

namespace Settings

/-- Options without a value that have no effect here. They choose how fast
the linker runs, how it prints, or something that is so in any case. -/
def ignored : List String :=
  ["verbose", "demangle", "no-demangle", "start-group", "end-group", "incremental", "no-incremental", "stats",
   "color-diagnostics", "no-color-diagnostics", "no-print-gc-sections", "no-allow-multiple-definition",
   "experimental-pic", "error-unresolved-symbols", "lto-debug-pass-manager"]

/-- Options with a value that have no effect here. -/
def ignoredValue : List String :=
  ["threads", "error-limit", "color-diagnostics", "thinlto-jobs", "thinlto-cache-dir", "thinlto-cache-policy",
   "lto-partitions", "mllvm", "flavor"]

/-- A number of at most 64 bits in some base. Lean's own reader would also take `1_0`. -/
def digits (base : Nat) (s : String) : Option Nat := do
  if s.isEmpty then none
  let n ← s.toLower.toList.foldlM (fun n c => do
    let d ← if c.isDigit then some (c.toNat-48) else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat-87) else none
    if d < base then some (base*n+d) else none) 0
  if n < 2^64 then some n else none

def expect (n : Option α) (reason : String) : Result α := n.elim (.error reason) .ok

/-- The value of an ordinary option, which is always decimal. -/
def number (s : String) : Result Nat := expect (digits 10 s) s!"number expected, but got '{s}'"

/-- The value of a `-z` option. Its first characters can give another base, and a
leading zero means octal. -/
def anyNumber (s : String) : Result Nat :=
  let rest := (s.drop 2).toString
  expect (match s.toList with
    | '0' :: 'x' :: _ | '0' :: 'X' :: _ => digits 16 rest
    | '0' :: 'b' :: _ | '0' :: 'B' :: _ => digits 2 rest
    | '0' :: 'o' :: _ => digits 8 rest
    | '0' :: _ :: _ => digits 8 s
    | _ => digits 10 s) s!"number expected, but got '{s}'"

/-- The bytes of `0x` and pairs of hexadecimal digits. The last may be alone. -/
def hexBytes (s : String) : Result (List UInt8) := do
  require (s.startsWith "0x") s!"unknown --build-id style {s}"
  let byte (c : List Char) : Result UInt8 := return (← expect (digits 16 (.ofList c)) s!"malformed --build-id {s}").toUInt8
  let rec go : List Char → Result (List UInt8)
    | a :: b :: rest => return (← byte [a, b]) :: (← go rest)
    | [a] => return [← byte [a]]
    | [] => .ok []
  go (s.drop 2).toString.toList

def flag? (s : Settings) : String → Option Settings
  | "no-entry" => some {s with options.entry := none}
  | "E" | "export-dynamic" => some {s with options.exportDynamic := true}
  | "no-export-dynamic" => some {s with options.exportDynamic := false}
  | "export-all" => some {s with options.exportAll := true}
  | "allow-undefined" => some {s with options.allowUndefined := true, options.ignoreExports := true, ignoreUndefined := true}
  | "import-undefined" => some {s with options.allowUndefined := true}
  | "gc-sections" => some {s with options.gc := true}
  | "no-gc-sections" => some {s with options.gc := false}
  | "whole-archive" => some {s with whole := true}
  | "no-whole-archive" => some {s with whole := false}
  | "start-lib" => some {s with lib := true}
  | "end-lib" => some {s with lib := false}
  | "import-memory" => some {s with importMemory := some ("env", "memory")}
  | "export-memory" => some {s with exportMemory := some "memory"}
  | "import-table" => some {s with importTable := true}
  | "export-table" => some {s with exportTable := true}
  | "growable-table" => some {s with growableTable := true}
  | "no-growable-memory" => some {s with growableMemory := false}
  | "shared-memory" => some {s with options.shared := true}
  | "stack-first" => some {s with stackFirst := true}
  | "no-stack-first" => some {s with stackFirst := false}
  | "merge-data-segments" => some {s with mergeSegments := true}
  | "no-merge-data-segments" => some {s with mergeSegments := false}
  | "shared" | "Bshareable" => some {s with shared := true}
  | "pie" | "pic-executable" => some {s with pie := true}
  | "no-pie" => some {s with pie := false}
  | "Bsymbolic" => some {s with options.symbolic := true}
  | "Bdynamic" | "dy" | "call_shared" => some {s with dynamicInputs := some true}
  | "Bstatic" | "static" | "dn" | "non_shared" => some {s with dynamicInputs := some false}
  | "shlib-sigcheck" => some {s with checkLibraries := true}
  | "no-shlib-sigcheck" => some {s with checkLibraries := false}
  | "r" | "relocatable" => some {s with relocatable := true}
  | "s" | "strip-all" => some {s with strip := .all}
  | "S" | "strip-debug" => some (if s.strip = .all then s else {s with strip := .debug})
  | "compress-relocations" => some {s with compress := true}
  | "check-features" => some {s with checkFeatures := true}
  | "no-check-features" => some {s with checkFeatures := false}
  | "fatal-warnings" => some {s with fatalWarnings := true}
  | "no-fatal-warnings" => some {s with fatalWarnings := false}
  | "build-id" => some {s with buildId := some .hash}
  | name => if ignored.contains name then some s else none

/-- An option whose value is joined with `=` or is the next argument. -/
def value? (s : Settings) (name : String) : Option (String → Result Settings) :=
  let size (f : Nat → Settings) : Option (String → Result Settings) := some fun v => return f (← label s!"--{name}" (number v))
  let commas (v : String) := (v.splitOn ",").filter (· ≠ "")
  match name with
  | "o" => some fun v => .ok {s with output := v}
  | "e" | "entry" => some fun v => .ok {s with options.entry := some (named v)}
  | "u" | "undefined" => some fun v => .ok {s with options.undefined := s.options.undefined ++ [named v]}
  | "export" => some fun v => .ok {s with options.exports := s.options.exports ++ [named v]}
  | "export-if-defined" => some fun v => .ok {s with options.exportsIfDefined := s.options.exportsIfDefined ++ [named v]}
  | "wrap" => some fun v => .ok {s with options.wraps := s.options.wraps ++ [named v]}
  | "L" => some fun v => .ok {s with directories := s.directories ++ [v]}
  | "l" => some fun v => .ok {s with inputs := s.inputs ++ [.library v s.whole s.dynamicInputs]}
  | "m" => some fun v => if v == "wasm32" || v == "wasm64" then .ok {s with options.wide := v == "wasm64"} else
      .error s!"unsupported emulation {v}"
  | "z" => some fun v => match v.splitOn "=" with
    | ["stack-size", n] => return {s with options.stackSize := ← anyNumber n}
    | _ => .error s!"unsupported option -z {v}"
  | "global-base" => size fun n => {s with globalBase := some n}
  | "table-base" => size fun n => {s with tableBase := n}
  | "initial-memory" => size fun n => {s with initialMemory := some n}
  | "initial-heap" => size fun n => {s with initialHeap := n}
  -- As in wasm-ld, 0 means no maximum.
  | "max-memory" => size fun n => {s with maxMemory := if n = 0 then none else some n}
  | "page-size" => some fun v => if v == "65536" then .ok s else .error "custom page sizes are not supported"
  | "keep-section" => some fun v => .ok {s with keepSections := s.keepSections ++ [named v]}
  | "features" => some fun v => .ok {s with features := some (commas (named v))}
  | "extra-features" => some fun v => .ok {s with extraFeatures := s.extraFeatures ++ commas (named v)}
  | "unresolved-symbols" => some fun v => match v with
    | "report-all" => .ok {s with options.dynamic := false, options.ignoreExports := false}
    | "import-dynamic" => .ok {s with options.dynamic := true, options.ignoreExports := true}
    | _ => .error s!"unsupported option --unresolved-symbols={v}"
  | "rpath" => some fun v => .ok {s with runpaths := s.runpaths ++ [named v]}
  | "soname" => some fun v => .ok {s with soname := some (named v)}
  | "rsp-quoting" => some fun v => if v == "posix" then .ok s else .error "unsupported option --rsp-quoting"
  | _ => if ignoredValue.contains name then some fun _ => .ok s else none

/-- An option whose value can only be joined with `=`, as it is optional. -/
def joined? (s : Settings) (name value : String) : Option (Result Settings) :=
  match name with
  | "export-memory" => some (.ok {s with exportMemory := some (named value)})
  | "import-memory" => some (match value.splitOn "," with
    | module :: name :: rest => .ok {s with importMemory := some (named module, named (",".intercalate (name :: rest)))}
    | _ => .ok {s with importMemory := some ("env", named value)})
  | "build-id" => some (match value with
    | "none" => .ok {s with buildId := none}
    | "fast" => .ok {s with buildId := some .hash}
    | "sha1" | "tree" | "uuid" | "md5" => .error s!"unsupported option --build-id={value}"
    | v => return {s with buildId := some (.bytes (← hexBytes v))})
  | _ => none

/-- Options that contradict each other. -/
def conflicts (s : Settings) : Result Unit := do
  require (!(s.importTable && s.exportTable)) "--import-table and --export-table may not be used together"
  require (!(s.relocatable && s.options.shared)) "-r and --shared-memory may not be used together"
  require (s.growableMemory || s.maxMemory.isNone) "--max-memory is incompatible with --no-growable-memory"
  if !s.relocatable then
    require (!(s.shared && s.pie)) "-shared and -pie may not be used together"
    require (!s.shared || s.exportMemory.isNone) "--export-memory is incompatible with --shared"
    if s.shared || s.pie then
      require (!s.exportTable) "-shared/-pie is incompatible with --export-table"
      for name in ["global-base", "table-base"] do
        require (!s.given.contains name) s!"--{name} may not be used with -shared/-pie"

/-- Letters that a value may follow directly. -/
def letters : List Char := ['e', 'L', 'l', 'm', 'o', 'u', 'z']

def step (s : Settings) (arg : String) (rest : List String) : Result (Settings × List String) := do
  if !arg.startsWith "-" ∨ arg = "-" then
    return ({s with inputs := s.inputs ++ [if s.lib then .member arg else .file arg s.whole s.dynamicInputs]}, rest)
  let body := (arg.drop (if arg.startsWith "--" then 2 else 1)).toString
  let name := (body.splitOn "=").head!
  let s := {s with given := name :: s.given}
  if name.length < body.length then
    let v := (body.drop (name.length+1)).toString
    if let some r := s.joined? name v then return (← r, rest)
    if name.length > 1 then if let some f := s.value? name then return (← f v, rest)
  else
    if let some t := s.flag? body then return (t, rest)
    if let some f := s.value? body then
      match rest with
      | v :: rest => return (← f v, rest)
      | [] => throw s!"{arg} needs a value"
  -- The level can also be the next argument, as `wasm-component-ld` passes it.
  if arg = "-O" then
    match rest with
    | _ :: rest => return (s, rest)
    | [] => throw "-O needs a value"
  if body.startsWith "O" ∨ body.startsWith "lto-" then return (s, rest)
  if !arg.startsWith "--" then if let c :: _ := body.toList then
    if letters.contains c then if let some f := s.value? c.toString then
      let s ← f (body.drop 1).toString
      return ({s with given := c.toString :: s.given}, rest)
  throw s!"unsupported option {arg}"

def parseFrom (s : Settings) : Nat → List String → Result Settings
  | _, [] => .ok s
  | 0, _ => .error "too many arguments"
  | n+1, arg :: rest => do
    let (s, rest) ← s.step arg rest
    s.parseFrom n rest

/-- The names that memory is exported by. -/
def memoryNames (s : Settings) : List String :=
  match s.exportMemory with
  | some name => [name]
  | none => if s.importMemory.isSome then [] else ["memory"]

/-- What follows from the kind of output. -/
def complete (s : Settings) : Settings :=
  if s.relocatable then s else
  let given (names : List String) := names.any s.given.contains
  let s := if !s.shared then s else {s with
    options.output := .library
    options.exportDynamic := s.options.exportDynamic || !given ["no-export-dynamic"]
    -- A loader runs the constructors.
    options.entry := if given ["e", "entry", "no-entry"] then s.options.entry else some "__wasm_call_ctors"
    importMemory := s.importMemory <|> some ("env", "memory")}
  let s := if s.pie then {s with options.output := .pie} else s
  let s := if s.options.movable then {s with tableBase := 0} else s
  -- A module that a loader places can leave anything to it.
  if s.options.movable ∧ s.ignoreUndefined then {s with options.dynamic := true} else s

def parse (args : List String) : Result Settings := do
  let s ← ({} : Settings).parseFrom args.length args
  s.conflicts
  let s := s.complete
  require (!(s.options.shared && (s.options.movable || s.options.dynamic))) "--shared-memory is not supported in modules that need a loader"
  return {s with options.memoryNames := s.memoryNames}

end Settings

/-! ## Finding the inputs -/

/-- Read an input. Unlike `readFile`, this passes over archive members that
are not objects, such as the metadata in Rust's libraries. -/
def loadFile [Disk m] (path : String) (whole : Bool) : m Input := do
  let b ← Disk.read path
  if !Archive.recognizes b then return ← Disk.lift (readInput path b)
  let members ← Archive.load path b
  let files ← Disk.lift (members.filterMapM fun f => do
    require (f.data.extract 0 4 != ⟨#[0x42, 0x43, 0xc0, 0xde]⟩) s!"{f.path}: LLVM bitcode needs LTO"
    if f.data.extract 0 4 != "\x00asm".toUTF8 then return none
    let (module, _) ← label f.path (readLayout f.data)
    if module.customs.any (·.name = "linking") then some <$> readObject f.path f.data else return none)
  return .archive path files whole

/-- A stub library is text that starts with `#STUB`. A line names a function and,
after a colon, what must be exported if it is used. -/
def stubs? (b : ByteArray) : Option (List (String × List String)) := do
  guard (b.extract 0 5 = "#STUB".toUTF8)
  let text ← String.fromUTF8? b
  return (text.splitOn "\n").filterMap fun line =>
    let line := line.trimAscii.toString
    if line.isEmpty ∨ line.startsWith "#" then none else
      match line.splitOn ":" with
      | [name] => some (name, [])
      | name :: rest => some (name.trimAscii.toString,
          ((":".intercalate rest).splitOn ",").map (·.trimAscii.toString) |>.filter (· ≠ ""))
      | [] => none

/-- Move the stub libraries among the inputs to the options. The first to
name a function counts. -/
def Settings.takeStubs [Disk m] (s : Settings) : m Settings := do
  let mut s := s
  let mut inputs := []
  for input in s.inputs do
    if let .file path .. := input then
      if let some stubs := stubs? (← Disk.read path) then
        let known := stubs.foldl (fun m (name, needs) => m.insertIfNew name needs) s.options.stubs
        s := {s with options.stubs := known}
        continue
    inputs := inputs ++ [input]
  return {s with inputs}

def Settings.load [Disk m] (s : Settings) : Named → m Input
  | .file path whole dynamic => do
    let i ← loadFile path whole
    if let .shared .. := i then if !usesLibraries dynamic then
      Disk.fail s!"attempted static link of dynamic object {path}"
    if let .shared .. := i then if s.options.shared then
      Disk.fail s!"--shared-memory is not supported with shared libraries: {path}"
    return i
  | .member path => do
    match ← loadFile path false with
    | .object o => return .archive "" #[o] false
    | i => return i
  | .library name whole dynamic => do
    for d in s.directories do
      if usesLibraries dynamic then
        let path := s!"{d}/lib{name}.so"
        if ← Disk.present path then
          if s.options.shared then Disk.fail s!"--shared-memory is not supported with shared libraries: {path}"
          return ← loadFile path whole
      let path := s!"{d}/lib{name}.a"
      if ← Disk.present path then return ← loadFile path whole
    Disk.fail s!"unable to find library -l{name}"
where
  usesLibraries (dynamic : Option Bool) : Bool := !s.relocatable && dynamic.getD s.options.movable

end WasmLink
