import SystemLink
import SystemLinkScript

/-! Open the inputs, link and publish. Called with the arguments that a
compiler driver gives its linker. -/
open SystemLink

private def isDir (p : String) : IO Bool := (System.FilePath.mk p).isDir

/-- Searched after every -L, as by GNU ld on Debian and Ubuntu. -/
private def systemDirs : List String :=
  ["=/usr/local/lib/x86_64-linux-gnu", "=/lib/x86_64-linux-gnu", "=/usr/lib/x86_64-linux-gnu",
   "=/usr/local/lib64", "=/lib64", "=/usr/lib64", "=/usr/local/lib", "=/lib", "=/usr/lib"]

private def expand (o : Options) (dir : String) : String :=
  match dir.dropPrefix? "=", dir.dropPrefix? "$SYSROOT" with
  | some d, _ | _, some d => o.sysroot ++ d.toString
  | _, _ => dir

/-- A shared library wins over an archive in the same directory. -/
private def search (o : Options) (name : String) (static : Bool) : IO String := do
  let names := match name.dropPrefix? ":" with
    | some file => [file.toString]
    | none => (if static then [] else [s!"lib{name}.so"]) ++ [s!"lib{name}.a"]
  for dir in o.dirs ++ (if o.builtin then systemDirs else []) do
    for n in names do
      let path := s!"{expand o dir}/{n}"
      if ← System.FilePath.pathExists path then
        unless ← isDir path do return path
  throw (IO.userError s!"cannot find -l{name}")

private def located (path : String) (r : Result α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError (if path.isEmpty then e else s!"{path}: {e}"))

private def openArchive (path : String) (b : ByteArray) (whole : Bool) : IO Input := do
  let dir := ((System.FilePath.mk path).parent.getD ".").toString
  let mut files := #[]
  for m in ← located "" (archive path b) do
    let (name,data) ← match m with
      | .bytes name data => pure (s!"{path}({name})",data)
      | .external file =>
        let full := if file.startsWith "/" then file else s!"{dir}/{file}"
        pure (full,← IO.FS.readBinFile full)
    -- Archives can hold files for other tools, such as Rust metadata.
    if isElf data then files := files.push (← located "" (ObjectFile.read name data))
  return .archive files whole

/-- `within` is the directory of the enclosing library script, and
`depth` bounds scripts that name each other. -/
private partial def openItem (o : Options) (script : Option String) (depth : Nat) : Item → IO (List Input)
  | .group items => do return [.group (← items.flatMapM (openItem o script depth))]
  | .library name mode => do openPath (← search o name mode.static) mode
  | .file path mode => do
    let path ← match script with
      | none => pure path
      | some dir =>
        -- A script in the sysroot names files of that system.
        if path.startsWith "=" then pure (expand o path)
        else if path.startsWith "/" then pure (o.sysroot ++ path)
        else if ← System.FilePath.pathExists path then pure path
        else
          let near := s!"{dir}/{path}"
          if ← System.FilePath.pathExists near then pure near else search o (":"++path) mode.static
    openPath path mode
where
  openPath (path : String) (mode : Mode) : IO (List Input) := do
    let b ← IO.FS.readBinFile path
    if isElf b then
      if Relr.Elf.number b 16 2 == 3 then
        if mode.static then throw (IO.userError s!"{path}: shared library in a static part of the link")
        return [.shared (← located "" (SharedFile.read path b)) mode.asNeeded]
      return [.object (← located "" (ObjectFile.read path b))]
    if isRegular b || isThin b then return [← openArchive path b mode.whole]
    if depth == 0 then throw (IO.userError s!"{path}: library scripts are nested too deeply")
    if b.size > 65536 || b.toList.contains 0 then throw (IO.userError s!"{path}: unknown file format")
    let text := spell (b.toList.map UInt8.toNat)
    let lib ← located path (Script.parse mode text)
    let dir := ((System.FilePath.mk path).parent.getD ".").toString
    let inner := {o with dirs := o.dirs ++ lib.dirs}
    lib.items.flatMapM (openItem inner (some dir) (depth-1))

/-- Expand `@FILE` arguments. Quotes and backslashes group characters. -/
private partial def responses (args : List String) (depth : Nat := 8) : IO (List String) :=
  args.flatMapM fun arg => do
    let some path := arg.dropPrefix? "@" | return [arg]
    unless ← System.FilePath.pathExists path.toString do return [arg]
    if depth == 0 then throw (IO.userError s!"{path}: response files are nested too deeply")
    let mut out := []
    let mut word : Option String := none
    let mut quote : Option Char := none
    let mut escaped := false
    for c in (← IO.FS.readFile path.toString).toList do
      if escaped then
        word := some ((word.getD "").push c)
        escaped := false
      else if c == '\\' then escaped := true
      else if quote == some c then quote := none
      else if quote.isSome then word := some ((word.getD "").push c)
      else if c == '"' || c == '\'' then
        quote := some c
        word := some (word.getD "")
      else if c.isWhitespace then
        out := word.toList ++ out
        word := none
      else word := some ((word.getD "").push c)
    responses (word.toList ++ out).reverse (depth-1)

/-- Replace the output only once it is complete. Unlinking first leaves
a running copy of the old program alone. -/
private def publish (path : String) (b : ByteArray) : IO Unit := do
  let part := s!"{path}.{← IO.Process.getPID}.part"
  try
    IO.FS.writeBinFile part b
    let all := {read := true, write := true, execution := true}
    let rx := {read := true, execution := true}
    IO.setAccessRights part {user := all, group := rx, other := rx}
    IO.FS.rename part path
  catch e =>
    try IO.FS.removeFile part catch _ => pure ()
    throw e

/-- Read the version script and dynamic lists. -/
private def withScripts (o : Options) : IO Options := do
  let read := fun (path : String) => do
    located path (LinkReference.Dynamic.VersionScript.parse (← IO.FS.readFile path))
  let versions ← match o.versionFile with
    | some path => read path
    | none => pure {}
  let mut lists : VersionScript := {}
  for path in o.listFiles do
    let s ← read path
    if !s.nodes.isEmpty then throw (IO.userError s!"{path}: a dynamic list has no versions")
    lists := {s with rules := lists.rules ++ s.rules}
  return {o with versions, dynamicList := lists}

def main (args : List String) : IO UInt32 := do
  try
    let args ← responses args
    if args == ["--version"] || args == ["-v"] then
      IO.println "Lean reference linker for Bald (compatible with GNU ld)"
      return 0
    let o ← located "" (Options.parse args)
    let o ← withScripts o
    let inputs ← o.items.flatMapM (openItem o none 8)
    if inputs.isEmpty then throw (IO.userError "no input files")
    publish o.output (← located "" (link o inputs))
    return 0
  catch e =>
    IO.eprintln s!"system-link: {e}"
    return 1
