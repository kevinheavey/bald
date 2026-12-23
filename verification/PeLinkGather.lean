import PeLinkReadArchive
import PeLinkPlan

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

/-- Whether an object on the command line defines a name. -/
private def definesName (inputs : List Input) (name : String) : Bool := inputs.any fun
  | .object o => o.symbols.any fun s => s.name == name && s.isGlobal && s.location != .undefined
  | _ => false

/-- The entry point and subsystem. `lld-link` infers what is missing from the
functions in object files, where MinGW always calls the same names. -/
def start (j : Job) (inputs : List Input) : Result (String × Nat) := do
  let has := definesName inputs
  let mains := [("main",3,"mainCRTStartup"),("wmain",3,"wmainCRTStartup"),("WinMain",2,"WinMainCRTStartup"),
    ("wWinMain",2,"wWinMainCRTStartup")].filter (has ·.1)
  let subsystem ← match j.subsystem, j.style, mains with
    | some n, _, _ => pure n
    | none, .gnu, _ => pure 3
    | none, .microsoft, m::_ => pure m.2.1
    | none, .microsoft, [] => throw "no subsystem is given, and the program has no main function"
  match j.entry, j.style, mains.find? (·.2.1 == subsystem) with
  | some e, _, _ => return (e,subsystem)
  | none, .gnu, _ => return (if subsystem == 2 then "WinMainCRTStartup" else "mainCRTStartup",subsystem)
  | none, .microsoft, some m => return (m.2.2,subsystem)
  | none, .microsoft, none => throw "no entry point is given, and the program has no main function"

/-- What the directives of the chosen files add to a job. -/
def directed (j : Job) (r : Resolved) : Result Job :=
  r.files.foldlM (init := j) fun j => fun
    | .object o => label o.path ((o.directives.flatMap Command.splitWindows).foldlM directive j)
    | .import _ => .ok j

structure Gathered where
  job : Job
  /-- The name of the entry point. -/
  entry : String
  resolved : Resolved
  deriving Inhabited

/-- `paths` were read already, and `extra` holds names that got an alternate. -/
def gatherFrom [Disk m] (j : Job) : Nat → List Input → List String → List String → m Gathered
  | 0, _, _, _ => Disk.fail "object files keep asking for more libraries"
  | fuel+1, inputs, paths, extra => do
    let (entry,subsystem) ← Disk.lift (start j inputs)
    let r ← Disk.lift (Resolved.run inputs (entry :: j.roots.toList))
    let k ← Disk.lift (directed j r)
    let news ← (wantedDefaults k).mapM (findDefault k)
    let news := (news.filter (!paths.contains ·)).eraseDups
    let undefined := r.table.undefined
    let names := (k.alternates.toList.filter fun a => undefined.contains a.1 && !extra.contains a.1)
    let names := names.foldl (fun done a => if done.any (·.1 == a.1) then done else done ++ [a]) []
    if news.isEmpty && names.isEmpty && k.entry == j.entry && k.subsystem == j.subsystem then
      return ⟨{ k with subsystem := some subsystem },entry,r⟩
    let more ← news.mapM fun p => do readInput p (← Disk.read p)
    -- Options that files give are read again in the next round.
    gatherFrom { j with entry := k.entry, subsystem := k.subsystem } fuel (names.map (.object ∘ alternate) ++ inputs ++ more)
      (paths ++ news) (extra ++ names.map (·.1))

def gather [Disk m] (j : Job) : m Gathered := do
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
  let inputs ← files.toList.mapM fun (p,whole) => do readInput p (← Disk.read p) whole
  gatherFrom j 64 (.object (linker j.style) :: inputs) (files.toList.map (·.1)) []

end PeLink.Link
