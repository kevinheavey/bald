import PeLinkReadArchive
import PeLinkReach
import PeLinkExportAll
import CoreLinkSearch

/-! Find and read the inputs of a job, and choose the files that take part.
A file that is loaded can ask for more libraries and change options, so this
repeats until nothing new is asked for. -/
namespace PeLink.Link
open CoreLink
open Std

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
    | .object o => label o.path ((o.words j.bfd).foldlM directive j)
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
  let e := if j.killAt && (j.bfd || j.target == .i386) then {e with name := cut j.bfd e.name} else e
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
    { e with link := link.getD e.link }

/-- Settle what is exported, and keep it in the image. -/
def share (j : Job) (r : Resolved) : Result (Job × Resolved) := do
  let all := j.exportAll.getD (j.style == .gnu && j.library && j.exports.isEmpty)
  let whole := fun (name : String) => (do
    let (f,k) ← r.named name
    let .object o ← r.files[f]? | none
    return (← o.symbols[k]?).name : Option String).getD name
  -- LLD cuts names for `--kill-at` before it merges the requests, and GNU ld at the end.
  let cuts := j.killAt && !j.bfd
  let merged ← mergeExports j.bfd whole (if cuts then j.exports.map (spelled j r) else j.exports)
  for name in merged.dropped do
    require (((r.table.find? name).bind (·.chosen)).isSome) s!"undefined symbol {name}, which an export that does not count leads to"
  let own := if all then (exportAll j.target j.bfd j.unexported j.privates j.wholes r).toList else []
  let own := if cuts then cutNamed Offered.wish (spelled j r) own else own
  -- LLD forgets what only an object says of a definition that is exported anyway.
  let replaced := if j.bfd then ∅ else Std.HashSet.ofList (own.map (·.name))
  let chosen := merged.chosen.filter fun e => !(e.directive && replaced.contains e.name)
  let named := Std.HashSet.ofList (chosen.map (·.name))
  let all := chosen ++ own.filter fun e => !named.contains e.name
  let all := if cuts then all else if j.killAt then cutNamed Offered.wish (spelled j r) all else all.map (spelled j r)
  let j := {j with exports := ← numberExports all.toArray}
  return (j,{r with roots := exported j ++ r.roots})

/-- Choices that `gatherFrom` leaves to its caller. Without
an entry point, nothing is asked for. -/
structure Rules (m : Type → Type) where
  start : Job → List Input → Result (Option String × Nat)
  directed : Job → Resolved → Result Job
  read : String → ByteArray → Bool → m Input
  /-- As in `Resolved`. -/
  lax : Bool := false

/-- The subsystem that the object files of the command line name, if the command does not. -/
def Job.hinted (j : Job) (inputs : List Input) : Result Job :=
  if j.style == .gnu || j.subsystem.isSome then .ok j else inputs.foldlM (init := j) fun j => fun
    | .object o => label o.path (o.words.foldlM (init := j) fun j arg =>
        match splitOption arg with
        | ("subsystem",some v) => do return {j with subsystem := (← j.setSubsystem v ',').subsystem}
        | _ => .ok j)
    | _ => .ok j

/-- `own` is the linker's file. `paths` are the files on the command line, `libraries` the others read so
far, by path, and `names` the libraries asked for so far. -/
def gatherFrom [Disk m] (rules : Rules m) (own : ObjectFile) (inputs : List Input) (paths : List String) (j : Job) :
    Nat → List (String × Input) → List Named → m Gathered
  | 0, _, _ => Disk.fail "object files keep asking for more libraries"
  | fuel+1, libraries, names => do
    let (entry,subsystem) ← Disk.lift (do rules.start (← j.hinted inputs) inputs)
    let positions := names.foldl (init := {}) fun m n =>
      (libraries.findIdx? (·.1 == n.path)).elim m (m.insert n.name)
    let asked := Std.HashSet.ofList (exported j)
    let r ← Disk.lift (Resolved.choose (q := {
      inputs, own := some own, positions, libraries := libraries.map (·.2), defaults := j.defaults.toList, banned := j.banned.toList
      -- LLD's MinGW driver looks at `-u` when all files are read, and then only for what a library has.
      includes := if j.style == .gnu then [] else j.roots.toList
      entry := entry.toList ++ exported j
      offered := j.target.decorate "_load_config_used" :: if j.style == .gnu then j.roots.toList else []
      alternates := j.alternates.toList
      automatic := j.automatic, target := j.target, lax := rules.lax, weaks := j.weaks
      guessed := fun name => j.target == .i386 && (j.style == .gnu && j.conventions || entry == some name || asked.contains name) }) 1024)
    let k ← Disk.lift (rules.directed j r)
    let news ← (r.wanted.eraseDups.filter fun name => !names.any (·.name == name)).mapM fun name => do
      return ({ name, path := ← findDefault k name } : Named)
    if news.isEmpty && k.entry == j.entry && k.subsystem == j.subsystem &&
        (exported k).all fun name => asked.contains name || ((r.table.find? name).bind (·.chosen)).isSome then
      let (k,r) ← Disk.lift (share k r)
      return ⟨{ k with subsystem := some subsystem },entry,r⟩
    let unread := (news.map (·.path)).eraseDups.filter fun p => !paths.contains p && !libraries.any (·.1 == p)
    let more ← unread.mapM fun p => do return (p,← rules.read p (← Disk.read p) false)
    -- Files that name a library are read again, now that it is there.
    let j := { j with entry := k.entry, subsystem := k.subsystem, exports := k.exports }
    gatherFrom rules own inputs paths j fuel (libraries ++ more) (names ++ news)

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
  let j := {j with wholes := (files.filter fun (f : String × Bool) => f.2).map fun (f : String × Bool) => f.1}
  let inputs ← files.toList.mapM fun (p,whole) => do rules.read p (← Disk.read p) whole
  let machine := j.machine <|> (inputs.findSome? fun
    | .object o => o.machine
    | _ => none)
  let j ← Disk.lift (j.settle (machine.getD .x64))
  let delayed := j.delayed.toList.map fun l => .object (delayStart j.target l)
  gatherFrom rules (added j.target) (delayed ++ inputs) (files.toList.map (·.1)) j 64 [] []

/-- Only MinGW linkers take a DLL in place of its import library. -/
def openInput [Disk m] (j : Job) (path : String) (b : ByteArray) (whole : Bool) : m Input := do
  if j.style == .microsoft && b.extract 0 2 == plain "MZ" then Disk.fail s!"{path}: a DLL in place of its import library"
  readInput path b whole

/-! ## GNU ld's way

It goes through libraries in the order of the command. -/

/-- For GNU ld a name on the command line needs a definition even if objects can do without. `lenient` are names that no library has. -/
def strengthen (roots : Array String) (lenient : List String) : Input → Input
  | .object f => .object { f with symbols := f.symbols.map fun s =>
      if s.weak.isSome && roots.contains s.name && !lenient.contains s.name then {s with weak := none} else s }
  | x => x

/-- A file that GNU ld may load. -/
structure Candidate where
  file : Input
  /-- Load it even if nothing needs it. -/
  whole : Bool
  /-- The names by which the library lists it. -/
  names : List String
  /-- The library, and the position in it. -/
  id : String × Nat

/-- What GNU ld loads. It goes through each library where the command names it, and through a
group until that gives nothing more. A name that is still missing afterwards is an error, and so it is for Bald. -/
def bfdSearch : Search (Resolved × HashSet (String × Nat)) Candidate where
  wants | (r,loaded), x => x.whole || !loaded.contains x.id && x.names.any fun name =>
    -- Unlike LLD, it takes a definition from a library over the fallback of a weak external.
    let open_ := fun name => ((r.table.find? name).any fun g => g.chosen.all (·.claim matches .fallback ..) && g.strict) && !r.headed name
    open_ name || name.startsWith "__imp_" && open_ (name.drop 6).toString && !(r.table.find? name).any (·.chosen.isSome)
  load | (r,loaded), x => return (← r.load x.file,loaded.insert x.id)

/-- Files between the ends of groups. -/
private def grouped (all : List (List α)) (now : Option (List α)) : List (α ⊕ Bool) → List (List α)
  | [] => (match now with | some g => g.reverse::all | none => all).reverse
  | .inl x :: rest => match now with
    | some g => grouped all (some (x::g)) rest
    | none => grouped ([x]::all) none rest
  | .inr open_ :: rest => grouped (match now with | some g => g.reverse::all | none => all) (if open_ then some [] else none) rest

/-- Load the linker's own files, the first without its names. GNU ld asks libraries for the lists of constructors and corrections that it makes
itself, but not for `Resolved.headers`. -/
def ownBfd (r : Resolved) : List ObjectFile → Result Resolved
  | [] => .ok r
  | o::more => do more.foldlM (fun r o => r.load (.object o)) (← r.begin o)

/-- Let the linker's own lists count, when all files are read. -/
def finishOwn (r : Resolved) : Result Resolved :=
  match r.files[0]? with
  | some (Loaded.object o) => if r.own then r.finish o else .ok r
  | _ => .ok r

/-- Choose among the files of the command line, where the ends of groups are marked. `added` are files of the linker's own, and
`names` are asked for before anything is read. -/
def chooseBfd (j : Job) (lax : Bool) (added : List ObjectFile) (names : List String) (files : List (Input ⊕ Bool)) : Result Resolved := do
  let members := fun (path : String) (ms : Array Input) (whole sorted : Bool) =>
    -- The sorted index of a Windows library lists only the first member with a name.
    (ms.foldl (init := (([] : List Candidate),({} : HashSet String))) fun (l,seen) x =>
      let names := if sorted then x.names.filter (!seen.contains ·) else x.names
      (⟨x,whole,names,path,l.length⟩::l,if sorted then seen.insertMany names else seen)).1.reverse
  let pool : Input → List Candidate := fun
    | .archive path ms whole sorted => members path ms whole sorted
    | x => [⟨x,true,[],"",0⟩]
  let r ← ownBfd {lax, weaks := j.weaks} added
  let r ← r.ask names
  let s ← bfdSearch.run (r,{}) (grouped [] none (files.map (·.map pool id)))
  let c : Choosing := {resolved := ← finishOwn s.1, alternates := j.alternates.toList, guessed := fun _ => j.target == .i386 && j.conventions}
  return (← c.substitute (c.alternates ++ c.guesses)).1.resolved

def gatherBfd [Disk m] (rules : Rules m) (added : Machine → List ObjectFile) (j : Job) : m Gathered := do
  let mut cache : HashMap String Input := {}
  let mut found : List (Input ⊕ Bool) := []
  for o in j.inputs do
    let whole := match o with
      | .file _ w | .library _ _ w => w
    if let .file path _ := o then
      if path == opens || path == closes then found := .inr (path == opens) :: found; continue
    let path ← find j o
    let x ← match cache[path]? with
      | some x => pure x
      | none => rules.read path (← Disk.read path) false
    cache := cache.insert path x
    found := .inl (match x with | .archive p ms _ s => .archive p ms whole s | x => x) :: found
  let files := found.reverse
  let inputs := files.filterMap (·.getLeft?)
  let machine := j.machine <|> (inputs.findSome? fun
    | .object o => o.machine
    | _ => none)
  let j ← Disk.lift (j.settle (machine.getD .x64))
  let (entry,subsystem) ← Disk.lift (rules.start j inputs)
  let r ← Disk.lift (chooseBfd j rules.lax (added j.target) (j.roots.toList ++ entry.toList) files)
  let k ← Disk.lift (rules.directed j r)
  return ⟨{k with subsystem := some subsystem},entry,r⟩

/-- `last` is the result, unless there is a reason to gather `again`. -/
def orAgain [Disk m] (settled : Bool) (last : Gathered) (again : m Gathered) : m Gathered := if settled then pure last else again

/-- Gather in GNU ld's way, and then find data of DLLs and make slots as `Resolved.run` does. -/
def gatherGnu [Disk m] (j : Job) : m Gathered := do
  let rules := fun (lenient : List String) => (⟨start,directed,fun path b whole => do
    return strengthen j.roots lenient (← openInput j path b whole),false⟩ : Rules m)
  let added := fun (t : Machine) => linker j.style t :: j.delayed.toList.map (delayStart t)
  let first ← gatherBfd (rules []) added j
  let lenient := first.resolved.table.undefined.filter j.roots.contains
  let first ← orAgain lenient.isEmpty first (gatherBfd (rules lenient) added j)
  let known := fun n => (first.resolved.table.find? n).any (·.chosen.isSome)
  let more := (exported first.job).filter (!known ·)
  let last ← orAgain more.isEmpty first (gatherBfd (rules lenient) added {j with roots := j.roots ++ more.toArray})
  let r ← Disk.lift (({resolved := last.resolved, automatic := j.automatic, target := last.job.target} : Choosing).settle [] 1024 false #[] [])
  let (k,r) ← Disk.lift (share last.job r)
  return ⟨k,last.entry,r⟩

def gather [Disk m] (j : Job) : m Gathered := do
  let j ← j.definitions.foldlM (init := j) fun j path => do
    Disk.lift (define j (← Disk.lift (label path (Definition.load (← Disk.read path) j.bfd))))
  let j ← Disk.lift (finish j)
  if j.bfd then gatherGnu j else gatherWith ⟨start,directed,openInput j,false⟩ (linker j.style) j

end PeLink.Link
