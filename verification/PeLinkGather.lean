import PeLinkReadArchive
import PeLinkReach
import PeLinkExportAll

/-! Find and read the inputs of a job, and choose the files that take part.
A file that is loaded can ask for more libraries and change options, so this
repeats until nothing new is asked for. -/
namespace PeLink.Link
open CoreLink

/-- The first of several paths that exists. -/
def firstPresent [Disk m] : List String → m (Option String)
  | [] => pure none
  | p::ps => do if ← Disk.present p then return some p else firstPresent ps

private def inside (directory name : String) : String :=
  if directory.isEmpty || directory.endsWith "/" then directory ++ name else directory ++ "/" ++ name

/-- The names that `-lNAME` can mean, in order of preference. -/
def libraryNames (archive : Bool) (name : String) : List String :=
  if name.startsWith ":" then [(name.drop 1).toString]
  else (if archive then [] else [s!"lib{name}.dll.a",s!"{name}.dll.a"]) ++ [s!"lib{name}.a",s!"{name}.lib"] ++
    if archive then [] else [s!"lib{name}.dll",s!"{name}.dll"]

def find [Disk m] (j : Job) : Operand → m String
  | .library name archive _ => do
    let some p ← firstPresent (j.searches.toList.flatMap fun d => (libraryNames archive name).map (inside d ·))
      | Disk.fail s!"cannot find library {name}"
    return p
  | .file path _ => do
    if ← Disk.present path then return path
    if j.style == .microsoft && !path.contains '/' then
      if let some p ← firstPresent (j.searches.toList.map (inside · path)) then return p
    Disk.fail s!"cannot open {path}"

/-- Give a library name from a directive its extension. -/
private def withLib (name : String) : String := if (name.splitOn ".").length > 1 then name else name ++ ".lib"

/-- Libraries that are asked for by name and not ignored. -/
def wantedDefaults (j : Job) : List String :=
  if j.banned.contains none then [] else
    let same := fun a b => (withLib a).toLower == (withLib b).toLower
    j.defaults.toList.filter fun name => !j.banned.any fun b => b.any (same name)

/-- MinGW objects name libraries without an extension. -/
def findDefault [Disk m] (j : Job) (name : String) : m String :=
  if j.style == .microsoft then find j (.file (withLib name) false)
  else do
    match ← firstPresent (j.searches.toList.map (inside · name)) with
    | some p => return p
    | none => find j (.library ((if name.toLower.endsWith ".lib" then (name.dropEnd 4).toString else name)) false false)

/-- Whether an object on the command line defines one of some names. -/
private def definesName (inputs : List Input) (names : String → Bool) : Bool := inputs.any fun
  | .object o => o.symbols.any fun s => names s.name && s.isGlobal && s.location != .undefined
  | _ => false

/-- The entry point and subsystem. `lld-link` infers what is missing from the
functions in object files, where MinGW always calls the same names. -/
def start (j : Job) (inputs : List Input) : Result (Option String × Nat) := do
  -- MinGW drivers write the underscore of an i386 name themselves.
  let decorate := fun (e : String) => if j.style == .gnu && e.startsWith "_" then e else j.target.decorate e
  if j.library then
    let entry := (j.entry.map decorate).getD (j.target.decorate (if j.style == .gnu then "DllMainCRTStartup" else "_DllMainCRTStartup"))
    return (if j.entryless then none else some entry,j.subsystem.getD 2)
  -- `WinMain` is called `_WinMain@16` on i386.
  let has := fun name => definesName inputs fun s =>
    s == j.target.decorate name || j.target == .i386 && isStdcall (j.target.decorate name) s
  let mains := [("main",3,"mainCRTStartup"),("wmain",3,"wmainCRTStartup"),("WinMain",2,"WinMainCRTStartup"),
    ("wWinMain",2,"wWinMainCRTStartup")].filter (has ·.1)
  let subsystem ← match j.subsystem, j.style, mains with
    | some n, _, _ => pure n
    | none, .gnu, _ => pure 3
    | none, .microsoft, m::_ => pure m.2.1
    | none, .microsoft, [] => throw "no subsystem is given, and the program has no main function"
  match j.entry, j.style, mains.find? (·.2.1 == subsystem) with
  | some e, _, _ => return (some (decorate e),subsystem)
  | none, .gnu, _ => return (some (decorate (if subsystem == 2 then "WinMainCRTStartup" else "mainCRTStartup")),subsystem)
  | none, .microsoft, some m => return (some (decorate m.2.2),subsystem)
  | none, .microsoft, none => throw "no entry point is given, and the program has no main function"

/-- What the directives of the chosen files add to a job. -/
def directed (j : Job) (r : Resolved) : Result Job :=
  r.files.foldlM (init := j) fun j => fun
    | .object o => label o.path ((o.directives.flatMap Command.splitWindows).foldlM directive j)
    | .import _ => .ok j

structure Gathered where
  job : Job
  /-- The name of the entry point, which a DLL can lack. -/
  entry : Option String
  resolved : Resolved
  deriving Inhabited

/-- A library that a file asks for, by the name that it uses. `path` was read
already if it is on the command line. -/
structure Named where
  name : String
  path : String

/-- The symbols that exports stand for. -/
def exported (j : Job) : List String := j.exports.toList.filterMap fun e => if e.forward.isSome then none else some e.symbol

/-- What importers write for an i386 function has the size of its arguments, even
if the export or, with `--kill-at`, its name does not. -/
private def spelled (j : Job) (r : Resolved) (e : Offered) : Offered :=
  if j.target != .i386 || e.forward.isSome then e else
    let link := do
      let (f,k) ← r.named e.symbol
      let .object o ← r.files[f]? | none
      let s ← o.symbols[k]?
      let size := (s.name.drop e.symbol.length).toString
      if isStdcall e.symbol s.name then some (e.link ++ size)
      -- A `__fastcall` function starts with `@` in place of the underscore.
      else if isStdcall ("@" ++ (e.symbol.drop 1).toString) s.name then some ("@" ++ (e.link.drop 1).toString ++ size)
      else none
    let e := { e with link := link.getD e.link }
    if j.killAt then { e with name := Offered.killAt e.name } else e

/-- Settle what is exported, and keep it in the image. -/
def share (j : Job) (r : Resolved) : Result (Job × Resolved) := do
  let all := j.exportAll.getD (j.style == .gnu && j.library && j.exports.isEmpty)
  let named := Std.HashSet.ofList (j.exports.toList.map (·.name))
  let more := if all then (exportAll j.target j.unexported j.privates r).filter fun e => !named.contains e.name else #[]
  let j := {j with exports := ← numberExports ((j.exports ++ more).map (spelled j r))}
  return (j,{r with roots := exported j ++ r.roots})

/-- Choices that `gatherFrom` leaves to its caller. Without
an entry point, nothing is asked for. -/
structure Rules (m : Type → Type) where
  start : Job → List Input → Result (Option String × Nat)
  directed : Job → Resolved → Result Job
  read : String → ByteArray → Bool → m Input

/-- `paths` are the files on the command line, `libraries` the others read so
far, by path, and `names` the libraries asked for so far. -/
def gatherFrom [Disk m] (rules : Rules m) (inputs : List Input) (paths : List String) (j : Job) :
    Nat → List (String × Input) → List Named → m Gathered
  | 0, _, _ => Disk.fail "object files keep asking for more libraries"
  | fuel+1, libraries, names => do
    let (entry,subsystem) ← Disk.lift (rules.start j inputs)
    let positions := names.foldl (init := {}) fun m n =>
      (libraries.findIdx? (·.1 == n.path)).elim m (m.insert n.name)
    let asked := Std.HashSet.ofList (exported j)
    let r ← Disk.lift (Resolved.run {
      inputs, positions, libraries := libraries.map (·.2), includes := j.roots.toList, defaults := wantedDefaults j
      entry := entry.toList ++ exported j, offered := [j.target.decorate "_load_config_used"], alternates := j.alternates.toList
      automatic := j.automatic, target := j.target
      guessed := fun name => j.target == .i386 && (j.style == .gnu && j.conventions || entry == some name || asked.contains name) })
    let k ← Disk.lift (rules.directed j r)
    let news ← ((wantedDefaults k).eraseDups.filter fun name => !names.any (·.name == name)).mapM fun name => do
      return ({ name, path := ← findDefault k name } : Named)
    if news.isEmpty && k.entry == j.entry && k.subsystem == j.subsystem &&
        (exported k).all fun name => asked.contains name || ((r.table.find? name).bind (·.chosen)).isSome then
      let (k,r) ← Disk.lift (share k r)
      return ⟨{ k with subsystem := some subsystem },entry,r⟩
    let unread := (news.map (·.path)).eraseDups.filter fun p => !paths.contains p && !libraries.any (·.1 == p)
    let more ← unread.mapM fun p => do return (p,← rules.read p (← Disk.read p) false)
    -- Files that name a library are read again, now that it is there.
    let j := { j with entry := k.entry, subsystem := k.subsystem, exports := k.exports }
    gatherFrom rules inputs paths j fuel (libraries ++ more) (names ++ news)

/-- Find and read everything that a job needs. `added` is the linker's own file. -/
def gatherWith [Disk m] (rules : Rules m) (added : Machine → ObjectFile) (j : Job) : m Gathered := do
  let files ← j.inputs.toList.mapM fun o => do
    let whole := match o with
      | .file _ w | .library _ _ w => w
    return (← find j o,whole)
  -- A library that is named again has nothing more to give.
  let object := fun (path : String) => path.toLower.endsWith ".o" || path.toLower.endsWith ".obj"
  let files := files.foldl (init := #[]) fun (done : Array (String × Bool)) (path,whole) =>
    match if object path then none else done.findIdx? (·.1 == path) with
    | some i => done.modify i fun f => (path,f.2 || whole)
    | none => done.push (path,whole)
  let inputs ← files.toList.mapM fun (p,whole) => do rules.read p (← Disk.read p) whole
  let machine := j.machine <|> (inputs.findSome? fun
    | .object o => o.machine
    | _ => none)
  let j ← Disk.lift (j.settle (machine.getD .x64))
  let delayed := j.delayed.toList.map fun l => .object (delayStart j.target l)
  gatherFrom rules (.object (added j.target) :: delayed ++ inputs) (files.toList.map (·.1)) j 64 [] []

/-- Only MinGW linkers take a DLL in place of its import library. -/
def openInput [Disk m] (j : Job) (path : String) (b : ByteArray) (whole : Bool) : m Input := do
  if j.style == .microsoft && b.extract 0 2 == plain "MZ" then Disk.fail s!"{path}: a DLL in place of its import library"
  readInput path b whole

def gather [Disk m] (j : Job) : m Gathered := do
  let j ← j.definitions.foldlM (init := j) fun j path => do
    Disk.lift (define j (← Disk.lift (label path (Definition.parse (← Disk.text path)))))
  let j ← Disk.lift (finish j)
  gatherWith ⟨start,directed,openInput j⟩ (linker j.style) j

end PeLink.Link
