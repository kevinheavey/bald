import SystemLinkCompareDebug

/-! `SystemLinkCompareDebugMain [OPTION]... FILE ARGUMENT...` checks a file that some
linker made from these arguments. The status is 1 if a part of the file is wrong,
and 2 if the checker cannot tell. -/
open SystemLink.Debug

def usage := "usage: SystemLinkCompareDebugMain [OPTION]... FILE [LINKER ARGUMENT]...
       SystemLinkCompareDebugMain --each FILE... -- [OPTION]... -- [LINKER ARGUMENT]...
  --linker=bald|gnu|lld    which linker made the file
  --map=FILE               read the link map from here
  --debug-file=FILE        read the separate debug file from here
  --stripped=FILE          also check a stripped copy
  --dwo=FILE               read a split unit from here
  --sha256=FILE=DIGEST     refuse to go on if an input is not this one"

structure Options where
  linker : Linker := .bald
  map : Option String := none
  debug : Option String := none
  stripped : Option String := none
  splits : List String := []
  pins : List (String × String) := []

def Options.read (o : Options) : List String → Check (Options × List String)
  | a::rest => do
    if !a.startsWith "--" then return (o,a::rest)
    match a.splitOn "=" with
    | "--linker"::name => read {o with linker := ← Linker.read (String.intercalate "=" name)} rest
    | "--map"::file => read {o with map := some (String.intercalate "=" file)} rest
    | "--debug-file"::file => read {o with debug := some (String.intercalate "=" file)} rest
    | "--stripped"::file => read {o with stripped := some (String.intercalate "=" file)} rest
    | "--dwo"::file => read {o with splits := String.intercalate "=" file::o.splits} rest
    | "--sha256"::parts@(_::_::_) =>
      read {o with pins := (String.intercalate "=" parts.dropLast,parts.getLastD "")::o.pins} rest
    | _ => unsupported s!"option {a}"
  | [] => return (o,[])

def base (path : String) : String := ((path.splitOn "/").getLast?).getD path

abbrev Go := ExceptT Problem IO

def pull (r : Check α) : Go α := ExceptT.mk (pure r)

def readFile (path : String) (part : String) : Go ByteArray := do
  if !(← System.FilePath.pathExists path) then throw (.wrong part s!"missing {path}")
  IO.FS.readBinFile path

/-- The files that split units name. The compiler's folder is where a debugger looks. -/
def findSplits (o : Options) (d : Dwarf) : Go (List Split) := do
  let mut out := []
  for (name,folder) in ← pull d.splits do
    let path := match o.splits.find? (base · == base name) with
      | some p => p
      | none => if name.startsWith "/" then name else folder ++ "/" ++ name
    if out.any (·.name == name) || !(← System.FilePath.pathExists path) then continue
    let f ← pull (File.read (← IO.FS.readBinFile path))
    out := ⟨name,(← pull f.carried).map fun s => (s.name,s.data)⟩::out
  return out

def run (args : List String) : Go Unit := do
  let (o,args) ← pull (Options.read {} args)
  let path::args := args | throw (.unsupported usage)
  for (file,digest) in o.pins do
    if !(← System.FilePath.pathExists file) then throw (.unsupported s!"missing input {file}")
    if CoreLink.hex (CoreLink.Sha.sha256 (← IO.FS.readBinFile file)) != digest then throw (.unsupported s!"changed input {file}")
  let args ← (CoreLink.Command.expand .gnu 16 args : IO _)
  let r ← pull (Request.read o.linker args)
  if let some (state,names,inputs) ← ExceptT.mk (partialInputs r.linker r.rest) then
    if r.style.isSome || r.map.isSome || r.debug.isSome then throw (.unsupported "a build ID, map or separate debug file with -r")
    let f ← pull (File.read (← IO.FS.readBinFile path))
    let test := fun free => Partial.check f r.linker state.job.options.flavor state.job.finish names inputs free
    let x : Partial.Report ← match test false with
      | .ok x => pure x
      | .error e =>
        -- Bald can arrange a section in another order. The first message is the clearer one.
        let some x := if r.linker == .bald then (test true).toOption else none | throw e
        pure x
    IO.println s!"Placed {x.pair.spots.size} sections of {x.pair.inputs.size} objects, with {x.symbols} symbols and {x.groups} groups."
    IO.println s!"Compared {x.records} relocations, and the unwind records of {x.unwind} functions."
    return
  let program ← pull (File.read (← IO.FS.readBinFile path))
  -- Undo the split first: the linker made its file and named it before.
  let f ← match r.debug with
    | none => do
      pull (must ((program.all ".gnu_debuglink").isEmpty) "debug link" "none was asked for")
      pure program
    | some name => do
      let name := if name.isEmpty then path ++ ".dbg" else name
      let data ← readFile (o.debug.getD name) "debug file"
      let name := (base name).toUTF8
      pull (program.linksTo name data)
      let debug ← pull (File.read data)
      pull (debug.mirrors program)
      if let some package := o.stripped then
        pull (program.stripped (← pull (File.read (← IO.FS.readBinFile package))) name (some data))
      pull (File.read (program.rejoin debug))
  if let (none,some package) := (r.debug,o.stripped) then
    pull (program.stripped (← pull (File.read (← IO.FS.readBinFile package))) .empty none)
  let p ← ExceptT.mk (plan r.linker r.rest)
  let ⟨c,x⟩ ← pull (check r.linker f p)
  IO.println s!"Placed {x.placed.at_.size} sections with {x.placed.references} references, {x.symbols} symbols and {x.notes} notes."
  IO.println s!"Compared {x.compared.joined.foldl (· + ·.fields.length) 0} fields in {x.compared.joined.size} debug sections, and {x.compared.pools.size} string tables."
  if let some m := x.retained then IO.println s!"Matched {m.count} retained relocations, and {m.unwind} of the unwind table."
  let d := x.dwarf
  let s ← pull (c.surveyed d (← findSplits o d) c.dead.isEmpty)
  IO.println s!"Found {s.functions} functions of {s.units} units, and {s.gone} that are not in the program."
  if let some name := r.map then
    let m ← pull (c.mapped x.sheet x.placed.at_ (← readFile (o.map.getD name) "map") (r.linker == .bald))
    IO.println s!"The map has {m.outputs} sections, {m.inputs} parts and {m.symbols} names."
  let style := if r.vague && (f.identity (some (.content 8))).isOk then some (.content 8) else r.style
  match ← pull (f.identify f.bytes style (r.linker != .bald)) with
  | none => IO.println (if r.style.isSome then "Another linker's build ID, of the right form." else "No build ID.")
  | some _ => IO.println "The build ID names this file."

def digest (path : String) (hash : ByteArray → ByteArray) : IO Unit := do
  IO.println (CoreLink.hex (hash (← IO.FS.readBinFile path)))

def status (args : List String) : IO (UInt32 × String) := do
  try
    match ← (run args).run with
    | .ok _ => return (0,"")
    | .error e => return (e.status,e.text)
  catch e => return (2,s!"unsupported: {e}")

/-- Check each file from the start, and end its report with a line of the status and the
message. This only saves starting a process for each file. -/
def each (args : List String) : IO Unit := do
  let (files,rest) := args.span (· != "--")
  let (options,rest) := (rest.drop 1).span (· != "--")
  for file in files do
    let (code,text) ← status (options ++ file::rest.drop 1)
    IO.println s!"== {code} {text.replace "\n" " "}"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "--each"::rest => each rest; return 0
    | ["--content-id",path] => digest path Hash.content; return 0
    | ["--tree-id",path] => digest path Hash.tree; return 0
    | ["--crc",path] => IO.println (Hash.crc (← IO.FS.readBinFile path)); return 0
    | _ =>
      let (code,text) ← status args
      if code != 0 then IO.eprintln text
      return code
  catch e =>
    IO.eprintln s!"unsupported: {e}"
    return 2
