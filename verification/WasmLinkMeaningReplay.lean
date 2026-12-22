import WasmLinkMeaningCheck
import WasmLinkRead
import WasmLinkMeaningFind

/-! Check a module that wasm-ld or Bald has linked, given its arguments:

    WasmLinkMeaningReplay a.wasm crt1.o main.o -L lib -lc --export=f

A module that cannot be checked is an error. -/
namespace WasmLink.Meaning
open CoreLink

/-- An input as the command line gives it. -/
inductive Named where
  | file (path : String) (whole : Bool)
  | library (name : String) (whole : Bool)
  /-- A `--start-lib` file, which acts like an archive member. -/
  | member (path : String)

structure Command where
  options : Options := {}
  inputs : List Named := []
  directories : List String := []
  whole : Bool := false
  lib : Bool := false
  /-- Names from `--export-memory`, and whether memory is imported. -/
  memoryNames : List String := []
  importMemory : Bool := false

/-- Options that change neither which program is linked nor how `Preserves`
should judge it. Those before `=` take a value. -/
def ignored : List String :=
  ["--strip-all", "-s", "--strip-debug", "-S", "--compress-relocations", "--fatal-warnings",
   "--no-fatal-warnings", "--no-demangle", "--demangle", "--merge-data-segments", "--no-merge-data-segments",
   "--stack-first", "--no-stack-first", "--verbose", "--gc-sections",
   "--export-table", "--growable-table", "--start-group", "--end-group", "--no-incremental",
   "--check-features", "--no-check-features", "-Bstatic", "-Bdynamic"]
def ignoredValue : List String :=
  ["--initial-memory", "--max-memory", "--global-base", "--threads", "--error-limit", "--features",
   "--extra-features", "--color-diagnostics", "--initial-heap", "--no-growable-memory", "--table-base"]

partial def parse (c : Command) : List String → Result Command
  | [] => .ok c
  | arg :: rest => do
    -- One dash or two, joined by `=` or not.
    let parts := arg.splitOn "="
    let name := parts.head!
    let value (k : String → Result Command) : Result Command :=
      if parts.length > 1 then do parse (← k (arg.drop (name.length+1)).toString) rest
      else match rest with
        | v :: rest => do parse (← k v) rest
        | [] => .error s!"{arg} needs a value"
    let options (f : Options → Options) : Result Command := parse {c with options := f c.options} rest
    let optionsWith (f : String → Options → Options) : Result Command :=
      value fun v => .ok {c with options := f v c.options}
    if ignored.contains arg ∨ arg.startsWith "-O" ∨ arg.startsWith "--lto-" then parse c rest
    else if name = "--import-memory" then parse {c with importMemory := true} rest
    else if name = "--export-memory" then
      -- Its value is always joined. The last one counts.
      parse {c with memoryNames := [if parts.length > 1 then (arg.drop (name.length+1)).toString else "memory"]} rest
    else if ignoredValue.contains name then value fun _ => .ok c
    else match name with
      | "-o" | "-m" => value fun _ => .ok c
      | "-flavor" => value fun _ => .ok c
      | "--build-id" => parse c rest
      | "--wrap" => optionsWith fun v o => {o with wraps := o.wraps ++ [named v]}
      | "--entry" | "-e" => optionsWith fun v o => {o with entry := some (named v)}
      | "--no-entry" => options fun o => {o with entry := none}
      | "--export" => optionsWith fun v o => {o with exports := o.exports ++ [named v]}
      | "--export-if-defined" => optionsWith fun v o => {o with exportsIfDefined := o.exportsIfDefined ++ [named v]}
      | "--undefined" | "-u" => optionsWith fun v o => {o with undefined := o.undefined ++ [named v]}
      | "--export-dynamic" | "-E" => options fun o => {o with exportDynamic := true}
      | "--export-all" => options fun o => {o with exportAll := true}
      | "--allow-undefined" | "--import-undefined" => options fun o => {o with allowUndefined := true}
      | "--no-gc-sections" => options fun o => {o with gc := false}
      | "--whole-archive" => parse {c with whole := true} rest
      | "--no-whole-archive" => parse {c with whole := false} rest
      | "--start-lib" => parse {c with lib := true} rest
      | "--end-lib" => parse {c with lib := false} rest
      | "-z" => match rest with
        | v :: rest => match v.splitOn "=" with
          | ["stack-size", n] => do
            let n ← must n.toNat? s!"malformed {v}"
            parse {c with options := {c.options with stackSize := n}} rest
          | _ => .error s!"unsupported option -z {v}"
        | [] => .error "-z needs a value"
      | "-L" => value fun v => .ok {c with directories := c.directories ++ [v]}
      | "-l" => value fun v => .ok {c with inputs := c.inputs ++ [.library v c.whole]}
      | _ =>
        if arg.startsWith "-L" then parse {c with directories := c.directories ++ [(arg.drop 2).toString]} rest
        else if arg.startsWith "-l" then
          parse {c with inputs := c.inputs ++ [.library (arg.drop 2).toString c.whole]} rest
        else if arg.startsWith "-" then .error s!"unsupported option {arg}"
        else parse {c with inputs := c.inputs ++ [if c.lib then .member arg else .file arg c.whole]} rest

/-- Read an input. Unlike `WasmLink.readFile`, this passes over archive members
that are not objects, such as the metadata in Rust's libraries. -/
def load (path : String) (whole : Bool) : IO Input := do
  let b ← IO.FS.readBinFile path
  if !Archive.recognizes b then return ← CoreLink.get (readInput path b)
  let files ← (← Archive.load path b).filterMapM fun m => CoreLink.get do
    if m.data.extract 0 4 != "\x00asm".toUTF8 then return none
    let (module, _) ← label m.path (readLayout m.data)
    if module.customs.any (·.name = "linking") then some <$> readObject m.path m.data else return none
  return .archive path files whole

def readNamed (c : Command) : Named → IO Input
  | .file path whole => load path whole
  | .member path => do
    match ← load path false with
    | .object o => return .archive "" #[o] false
    | i => return i
  | .library name whole => do
    for d in c.directories do
      let path := s!"{d}/lib{name}.a"
      if ← System.FilePath.pathExists path then return ← load path whole
    throw (IO.userError s!"cannot find -l{name}")

def verify (path : String) (args : List String) : IO Unit := do
  let c ← CoreLink.get (parse {} args)
  let inputs ← c.inputs.mapM (readNamed c)
  let memoryNames := if c.memoryNames.isEmpty ∧ !c.importMemory then ["memory"] else c.memoryNames
  let link ← CoreLink.get (resolve {c.options with memoryNames} inputs)
  let out ← CoreLink.get (readView path (← IO.FS.readBinFile path))
  let image := link.find out.module
  CoreLink.get (check link out.module image)
  let things := image.place.toList.map (·.1)
  let count (test : Thing → Bool) := things.countP test
  IO.println s!"{count fun | .func .. => true | _ => false} functions, {count fun | .data .. => true | _ => false} data, {things.length} things"

end WasmLink.Meaning

def main : List String → IO UInt32
  | out :: args => do
    try WasmLink.Meaning.verify out args; return 0
    catch e => IO.eprintln s!"{out}: {e}"; return 1
  | [] => do IO.eprintln "usage: WasmLinkMeaningReplay OUTPUT WASM-LD-ARGUMENTS..."; return 2
