import MachoLinkFrames
import MachoLinkImage
import MachoLinkObjc
import MachoLinkFrames
import MachoLinkRead
import MachoLinkResolve
import MachoLinkResolver
import CoreLinkArchive

/-! Find and read every file of a link: those on the command line, the
libraries that they pass on, and those that objects ask for. -/
namespace MachoLink
open CoreLink
open Std

/-- A library that the image may load. -/
structure Linked where
  library : Library
  loading : Loading
  /-- Its own names and those of the private libraries that it passes on. -/
  names : Array LibraryExport
  position : Nat
  /-- Nobody named it on the command line, so it is loaded only if it is used. -/
  implicit : Bool := false
  /-- Libraries where some of its names were before. If the image loads one for these, that will do. -/
  older : List String := []
  /-- The first request for it by the command or an object, if it isn't only passed on. -/
  asked : Option Nat := none
  /-- The library whose file has some of the names, if this is an older home of them. -/
  file : Option String := none
  deriving Inhabited

/-- How to load a library that is asked for in two ways, in either order. -/
def _root_.MachoLink.Loading.both (a b : Loading) : Loading :=
  if a == .reexport || b == .reexport then .reexport else if a == .upward || b == .upward then .upward
  else if a == .weak || b == .weak then .weak else .regular

/-- What two requests for one library ask for together. How the command names it counts for more than what objects and other libraries ask for. -/
def Linked.both (x y : Linked) : Linked :=
  { x with loading := if x.implicit == y.implicit then x.loading.both y.loading else if x.implicit then y.loading else x.loading
           implicit := x.implicit && y.implicit, names := x.names ++ y.names, older := x.older ++ y.older
           asked := x.asked.or y.asked, file := x.file.or y.file }

/-- What a `$ld$` name does for one system version. -/
inductive Special where
  | hide (name : String)
  | add (name : String)
  | install (name : String)
  /-- An older library had the name, or if empty, all of them. -/
  | previous (install : String) (compatibility : Option Nat) (name : String)
  | nothing
  deriving Repr, Inhabited

/-- `$ld$hide$os10.4$_name`, for example, holds only for that deployment target. -/
def Special.read (p : Platform) (name : String) : Result Special := do
  let some rest := name.dropPrefix? "$ld$" | return .nothing
  let action::rest := rest.toString.splitOn "$" | return .nothing
  let conditional := fun (rest : List String) (always : Bool) => do
    match rest with
    | condition::rest =>
      match condition.dropPrefix? "os" with
      | some v =>
        if (condition.toList.drop 2).head?.any Char.isDigit then
          return ((← Read.readVersion v.toString) == p.minimum,"$".intercalate rest)
        else return (always,"$".intercalate (condition::rest))
      | none => return (always,"$".intercalate (condition::rest))
    | [] => return (false,"")
  let when_ := fun (r : Bool × String) (s : String → Special) => if r.1 then s r.2 else .nothing
  match action with
  | "hide" => return when_ (← conditional rest true) .hide
  | "add" => return when_ (← conditional rest false) .add
  | "install_name" => return when_ (← conditional rest false) .install
  | "previous" =>
    let old::compatibility::platform::first::stop::rest := rest | throw s!"malformed name {name}"
    let applies := platform.toNat? == some p.id && (← Read.readVersion first) ≤ p.minimum &&
      p.minimum < (← Read.readVersion stop)
    if !applies then return .nothing
    let compatibility ← if compatibility.isEmpty then pure none else some <$> Read.readVersion compatibility
    return .previous old compatibility ("$".intercalate (if rest.getLast? == some "" then rest.dropLast else rest))
  | _ => return .nothing

/-- Apply the `$ld$` names of a library. The result starts with the library
itself. The others stand for older homes of single names. -/
def Library.interpret (p : Platform) (l : Library) : Result (List Library) := label l.path do
  let mut main := l
  let mut hidden : HashSet String := {}
  let mut added := #[]
  let mut others := []
  for e in l.exports do
    if !e.name.startsWith "$ld$" then continue
    match ← Special.read p e.name with
    | .hide name => hidden := hidden.insert name
    | .add name => added := added.push ⟨name,false,false⟩
    | .install name => main := { main with installName := name }
    | .previous install compatibility "" =>
      main := { main with installName := install, compatibility := compatibility.getD main.compatibility }
    | .previous install compatibility name =>
      let old := l.exports.find? (·.name == name)
      others := { l with installName := install, compatibility := compatibility.getD l.compatibility
                         exports := #[old.getD ⟨name,false,false⟩], reexports := [], clients := [] } :: others
    | .nothing => pure ()
  let gone := others.foldl (fun h o => h.insert o.exports[0]!.name) hidden
  let exports := (l.exports ++ added).filter fun e => !e.name.startsWith "$ld$" && !gone.contains e.name
  return { main with exports } :: others.reverse

namespace Inputs
variable {m : Type → Type} [Disk m]

def firstPresent : List String → m (Option String)
  | [] => return none
  | p::ps => do if ← Disk.present p then return some p else firstPresent ps

/-- A path in each SDK, then on this system. -/
def rooted (o : Options) (path : String) : List String :=
  if path.startsWith "/" then o.roots.map (· ++ path) ++ [path] else [path]

/-- The system's own directories are only in the SDK, if there is one. -/
def standard (o : Options) (dirs : List String) : List String :=
  if o.bare then [] else if o.roots.isEmpty then dirs else dirs.flatMap fun d => o.roots.map (· ++ d)

def libraryPaths (o : Options) (name : String) : List String :=
  let dirs := o.libraries.flatMap (rooted o) ++ standard o ["/usr/lib","/usr/local/lib"]
  let in_ := fun (extensions : List String) => dirs.flatMap fun d => extensions.map fun e => s!"{d}/lib{name}{e}"
  if name.endsWith ".o" then dirs.map fun d => s!"{d}/{name}"
  else if o.dylibsFirst then in_ [".tbd",".dylib"] ++ in_ [".a"] else in_ [".tbd",".dylib",".a"]

def frameworkPaths (o : Options) (name : String) : List String :=
  let dirs := o.frameworks.flatMap (rooted o) ++ standard o ["/Library/Frameworks","/System/Library/Frameworks"]
  dirs.flatMap fun d => [s!"{d}/{name}.framework/{name}.tbd",s!"{d}/{name}.framework/{name}"]

def requestPaths (o : Options) : Request → List String
  | .path p _ _ => if p.endsWith ".o" then [p] else rooted o p
  | .named name _ _ => libraryPaths o name
  | .framework name _ => frameworkPaths o name

def Request.show : Request → String
  | .path p _ _ => p
  | .named name _ _ => s!"-l{name}"
  | .framework name _ => s!"-framework {name}"

def leaf (path : String) : String := (path.splitOn "/").getLast?.getD path

/-- A stub stands beside the dylib that it describes. -/
def described (path : String) : List String :=
  let stem := if path.endsWith ".dylib" then (path.dropEnd 6).toString else path
  [s!"{stem}.tbd",path]

/-- Where a library may be that another one passes on, whose own path is `from_`. -/
def reexportPaths (o : Options) (from_ : Library) (name : String) : List String :=
  let directory := fun (p : String) => "/".intercalate (p.splitOn "/").dropLast
  let beside := fun (p : String) => match p.dropPrefix? "@loader_path/" with
    | some rest => let d := directory from_.path; if d == "" then rest.toString else s!"{d}/{rest}"
    | none => p
  let near := o.libraries.flatMap (rooted o) |>.map fun d => s!"{d}/{leaf name}"
  let named := match name.dropPrefix? "@rpath/" with
    | some rest => (from_.runpaths ++ o.runpaths).map fun r => s!"{beside r}/{rest}"
    | none => match name.dropPrefix? "@executable_path/" with
      | some rest => [s!"{directory o.output}/{rest}"]
      | none => [beside name]
  (near ++ named.flatMap (rooted o)).flatMap described

/-- Read a library and the ones that its stub describes too. -/
def readLibrary (want : Wanted) (path : String) : m (Array Library) := do
  match ← Disk.lift (readFile path want (← Disk.read path)) with
  | .libraries ls => return ls
  | _ => Disk.fail s!"{path}: not a library"

/-- Whether programs may load a library that they know only through others: one directly
in `/usr/lib`, or the main file of a framework of the system. -/
def isPublic (o : Options) (l : Library) : Bool :=
  let parts := l.installName.splitOn "/"
  !o.umbrellas && l.clients.isEmpty && match parts with
    | ["","usr","lib",_] => true
    | "" :: "System" :: "Library" :: "Frameworks" :: folder :: _ => some folder == (parts.getLast?.map (· ++ ".framework"))
    | _ => false

/-- What a library offers. -/
structure Passed where
  /-- Its own names and those that it passes on. -/
  names : Array LibraryExport
  /-- Public libraries that it passes on, with older homes of single names and all
  their other names. The image loads these itself, since other versions of the
  first library may not pass them on. -/
  others : Array (Library × List Library × Array LibraryExport) := #[]
  /-- Older homes of single names of the private ones. -/
  older : List Library := []
  /-- What each library passes on. -/
  passes : List (String × List String) := []
  /-- The names of libraries seen so far, with their own install names. -/
  done : List (String × String)

/-- Follow the libraries that one passes on. -/
def passed (o : Options) (p : Platform) (want : Wanted) : Nat → Array Library → Library → List (String × String) → m Passed
  | 0, _, l, _ => Disk.fail s!"{l.path}: libraries pass each other on too deeply"
  | fuel+1, beside, l, done => do
    let mut x : Passed := { names := l.exports, done }
    let mut own := []
    for name in l.reexports do
      if let some known := x.done.lookup name then own := known :: own; continue
      let (found,beside) ← match beside.find? (·.installName == name) with
        | some y => pure (y,beside)
        | none => do
          let some path ← firstPresent (reexportPaths o l name)
            | Disk.fail s!"{l.path}: cannot find {name}, which it passes on"
          let ls ← readLibrary want path
          pure (ls[0]!,ls)
      let (found,older) := match ← Disk.lift (found.interpret p) with
        | l::ls => (l,ls)
        | [] => (found,[])
      own := found.installName :: own
      let more ← passed o p want fuel beside found ((name,found.installName) :: x.done)
      x := { x with done := more.done, passes := x.passes ++ more.passes }
      x := if isPublic o found then { x with others := x.others ++ #[(found,older ++ more.older,more.names)] ++ more.others }
        else { x with names := x.names ++ more.names, others := x.others ++ more.others, older := x.older ++ older ++ more.older }
    return { x with passes := (l.installName,own.reverse) :: x.passes }

end Inputs

/-- Everything read so far. -/
structure Inputs where
  /-- Archives are pools of members, and any other file is one of its own. -/
  pools : Array (String × List Candidate) := #[]
  linked : Array Linked := #[]
  /-- Paths and install names of the libraries in `linked`. -/
  whole : HashSet (String × String) := {}
  /-- What to do again if a later request names the same file. -/
  paths : HashSet String := {}
  /-- What each library passes on. -/
  passes : List (String × List String) := []
  /-- How many requests there were, and the ends of rounds. -/
  asks : Nat := 0
  /-- The position after the command's requests, and after those of each round of objects. -/
  rounds : List Nat := []
  deriving Inhabited

namespace Inputs
variable {m : Type → Type} [Disk m]

/-- The name by which libraries know this output. -/
def clientNames (o : Options) : List String :=
  let own := leaf (o.install.getD o.output)
  let stem := ((own.dropPrefix "lib").toString.splitOn ".").headD own
  o.client.elim [own,stem] ([·])

/-- Add a library, or its names to another with the same install name. Two libraries
can have the same older home. -/
def link (x : Inputs) (l : Linked) : Inputs :=
  match x.linked.findIdx? (·.library.installName == l.library.installName) with
  | none => { x with linked := x.linked.push l }
  | some i => { x with linked := x.linked.modify i (·.both l) }

/-- Add a library with the older homes of its names, once. An older home comes first, so that it wins. -/
def linkWhole (x : Inputs) (l : Linked) (older : List Library) : Inputs :=
  let key := (l.library.path,l.library.installName)
  if x.whole.contains key then x.link { l with names := #[] }
  else
    let x := older.foldl (fun x y => x.link { library := y, loading := l.loading, names := y.exports, position := l.position, implicit := true, file := some l.library.installName }) x
    { x.link { l with older := older.map (·.installName) } with whole := x.whole.insert key }

def addLibrary (o : Options) (p : Platform) (want : Wanted) (x : Inputs) (position : Nat) (ls : Array Library)
    (loading : Loading) (implicit : Bool) : m Inputs := do
  let some l := ls[0]? | Disk.fail "empty library"
  Disk.lift (require (l.clients.isEmpty || (clientNames o).any l.clients.contains)
    s!"{l.path}: only {", ".intercalate l.clients} may link to it directly")
  let main::older ← Disk.lift (l.interpret p) | Disk.fail "empty library"
  let y ← passed o p want 64 ls main [(l.installName,main.installName)]
  let x := x.linkWhole { library := main, loading, names := y.names, position, implicit, asked := some position } (older ++ y.older)
  let x := { x with passes := x.passes ++ y.passes }
  -- If a library is missing, so may be the ones that it passes on.
  let inherited := if loading == .weak then Loading.weak else .regular
  return y.others.foldl (fun x (l,older,names) => x.linkWhole { library := l, loading := inherited, names, position, implicit := true } older) x

/-- `optional` is for requests by objects, whose file may be missing. -/
def add (o : Options) (p : Platform) (want : Wanted) (optional : Bool) (x : Inputs) (r : Request) : m Inputs := do
  let (whole,loading) := match r with
    | .path _ w l => (w || o.all,l)
    | .named name w l => (w || o.all || optional && o.swift && name.startsWith "swift",l)
    | .framework _ l => (o.all,l)
  let some path ← firstPresent (requestPaths o r)
    | if optional then return x else Disk.fail s!"cannot find {Request.show r}"
  let position := x.asks
  let x := { x with asks := position+1 }
  if path.endsWith ".a" && x.paths.contains path then
    if !whole then return x
    return { x with pools := x.pools.map fun (q,cs) => if q == path then (q,cs.map ({ · with always := true })) else (q,cs) }
  let x := { x with paths := x.paths.insert path }
  let one := fun (f : ObjectFile) => { x with pools := x.pools.push (path,[.new path (.ok f) true position]) }
  match ← Disk.lift (readFile path want (← Disk.read path)) with
  | .object f => return one (← Disk.lift f.expand)
  | .libraries ls => addLibrary o p want x position ls loading optional
  | .archive data =>
    let members ← Archive.load path data
    let candidates := members.toList.map fun y =>
      let file : Result ObjectFile := do match ← readFile y.path want y.data with
        | .object f => f.expand
        | _ => throw s!"{y.path}: not an object"
      let some := fun test => file.toOption.any test
      -- Libraries that objects ask for are not affected by -ObjC.
      (Candidate.new y.path file (whole || o.objc && !optional && some Objc.forced) position,some Objc.hasClass)
    -- LLD loads classes before categories.
    let (first,rest) := if o.objc && !whole then candidates.partition (·.2) else (candidates,[])
    return { x with pools := x.pools.push (path,(first ++ rest).map (·.1)) }

/-- The names of the program that will load a bundle. -/
def loaderNames (want : Wanted) (path : String) : m (List (String × Offered)) := do
  let b ← Disk.read path
  let v ← Disk.lift (label path do Image.read (← Read.choose want.arch b))
  Disk.lift (require (v.kind == 2) s!"{path}: only a program can load a bundle")
  return v.exports.toList.map fun e => (e.name,⟨⟨.main,e.weak,e.target matches .threadLocal _⟩,0⟩)

/-- One more library has a name. The first one provides it, but a definition that isn't weak comes before those that are. -/
def provide (known : Option Offered) (new : Offered) : Offered :=
  match known with
  | some old => if old.provider.weak && !new.provider.weak then new else old
  | none => new

/-- Those that haven't been seen, each once. -/
def unseen (seen : List String) : List String → List String
  | [] => []
  | l :: ls => if seen.contains l then unseen seen ls else l :: unseen (l :: seen) ls

def bytes (s : String) : List Nat := s.toByteArray.data.toList.map (·.toNat)

/-- Linkers sort install names by their bytes. -/
def sorts (a b : String) : Bool := decide (bytes a ≤ bytes b)

/-- The libraries that others pass on, level by level. In each level, those that pass on others come by name, and what
each of them passes on in the order of its list. -/
def levels (passes : List (String × List String)) : Nat → List String → List String → List String
  | 0, _, _ => []
  | fuel+1, seen, level =>
    match unseen seen ((level.mergeSort sorts).flatMap fun l => (passes.lookup l).getD []) with
    | [] => []
    | next => next ++ levels passes fuel (next ++ seen) next

/-- What the libraries of each round pass on, with the position after that round. What the command's own objects ask for is known from
the start, and so doesn't count as only passed on. -/
def passedOn (x : Inputs) (asked : List (String × Nat)) : List Nat → Nat → List (String × Nat) → List (String × Nat)
  | [], _, out => out
  | stop::rounds, start, out =>
    let known := (asked.filter (·.2 < if start == 0 then rounds.headD stop else stop)).map (·.1)
    let level := (asked.filter fun a => decide (start ≤ a.2) && decide (a.2 < stop)).map (·.1)
    let new := levels x.passes ((x.passes.flatMap (·.2)).length+1) (known ++ out.map (·.1)) level
    passedOn x asked rounds (stop+1) (out ++ new.map (·,stop))

/-- The libraries in the order in which names are searched in them. LLD searches what a library passes on together with
it. Apple's linker first searches all that the command asks for and then what these libraries pass on, and in the same way what
objects ask for in each round. An older home of names is searched with the library whose file has them. -/
def arrange (x : Inputs) (rules : Rules) : Inputs :=
  if !rules.passedLast then x else
  let asked := x.linked.toList.filterMap fun l => l.asked.map (l.library.installName,·)
  let passed := x.passedOn asked x.rounds 0 []
  let before := fun (a b : Nat × Nat) => decide (a.1 < b.1) || a.1 == b.1 && decide (a.2 ≤ b.2)
  let places := fun (name : String) => ((asked.lookup name).map (·,0)).toList ++
    ((passed.zipIdx.find? (·.1.1 == name)).map fun ((_,stop),k) => (stop,k+1)).toList
  let place := fun (l : Linked) => ((places l.library.installName ++ l.file.elim [] places).mergeSort before).headD (x.asks,0)
  let all := x.linked.toList.map fun l => (place l,l)
  { x with linked := ((all.mergeSort fun a b => before a.1 b.1).map fun (p,l) => { l with position := p.1 }).toArray }

/-- What the libraries define, in the order in which they are searched. -/
def exports (x : Inputs) : List (String × Offered) :=
  x.linked.toList.zipIdx.flatMap fun (l,i) => l.names.toList.map fun e => (e.name,⟨⟨.library i,e.weak,e.threadLocal⟩,l.position⟩)

/-- Where each name comes from. The program that loads the image comes before all libraries. -/
def offered (x : Inputs) (loader : List (String × Offered)) : HashMap String Offered :=
  x.exports.foldl (fun out (name,e) => out.insert name (provide out[name]? e)) (HashMap.ofList loader)

/-- The last of the files, which it read last, if there is a file made by `Objc`. -/
def owned (r : Resolved) (needs : Objc.Needs) : Resolved :=
  { r with made := if needs == {} then none else some (r.files.size-1) }

/-- The selector stubs that objects need, as another file. -/
def stubs (o : Options) (want : Wanted) (x : Inputs) (needs : Objc.Needs) : Result (List (List Candidate)) := do
  if needs == {} then return [] else
  let f ← Objc.object want.arch o.smallStubs needs
  return [[Candidate.new f.path (.ok f) true x.asks]]

/-- No more requests in this round. -/
def close (x : Inputs) : Inputs := { x with rounds := x.rounds ++ [x.asks], asks := x.asks+1 }

/-- Linkers sort what objects ask for: frameworks first, and then libraries, each by name. -/
def before (a b : Request) : Bool :=
  let key : Request → Nat × String := fun
    | .framework name _ => (0,name)
    | .named name _ _ => (1,name)
    | .path name _ _ => (2,name)
  decide ((key a).1 < (key b).1) || (key a).1 == (key b).1 && decide ((key a).2 ≤ (key b).2)

/-- Add the libraries that the objects ask for, apart from those in `done`. The result says whether there were any. -/
def grow (o : Options) (p : Platform) (want : Wanted) (x : Inputs) (done : HashSet (List String)) (files : Array ObjectFile) :
    m (Inputs × HashSet (List String) × Bool) := do
  let mut asked := #[]
  let mut done := done
  for f in files do
    for args in f.options do
      if done.contains args then continue
      done := done.insert args
      asked := asked ++ (← Disk.lift (label f.path (Options.requests_ args)))
  let mut x := x
  for q in asked.toList.mergeSort before do x ← x.add o p want true q
  return (x.close,done,!asked.isEmpty)

/-- Apple's linker adds what the objects of the command ask for before it searches archives. -/
def eager (o : Options) (p : Platform) (want : Wanted) (passedLast : Bool) : Nat → Inputs → HashSet (List String) → m (Inputs × HashSet (List String))
  | 0, _, _ => Disk.fail "objects keep asking for more libraries"
  | fuel+1, x, done => if !passedLast then return (x,done) else do
    let files := (x.pools.toList.flatMap (·.2)).filterMap fun c => if c.always then c.file.toOption else none
    let (x,done,more) ← x.grow o p want done files.toArray
    if more then eager o p want passedLast fuel x done else return (x,done)

/-- Resolve, then add the libraries that the objects ask for and the selector
stubs that they need, until they ask for nothing new. -/
def settle (o : Options) (p : Platform) (want : Wanted) (loader : List (String × Offered)) (roots : List String) (rules : Rules := {}) :
    Nat → Inputs → HashSet (List String) → Objc.Needs → m (Inputs × Resolved)
  | 0, _, _, _ => Disk.fail "objects keep asking for more libraries"
  | fuel+1, x, done, needs => do
    let x := x.arrange rules
    let start : Resolved := { offered := x.offered loader, lookup := o.lookup, dynamic := o.dynamic }
    let last ← Disk.lift (stubs o want x needs)
    let r ← Disk.lift (Resolved.run start (x.pools.toList.map (·.2) ++ last) roots rules)
    let r := owned r needs
    let (x,done,more) ← x.grow o p want done r.files
    let next ← Disk.lift (Objc.needs r.given)
    if more || next != needs then settle o p want loader roots rules fuel x done next else return (x,r)

end Inputs

/-- What the first stage of a link finds out. -/
structure Job where
  options : Options
  arch : Arch
  platform : Platform
  linked : Array Linked
  resolved : Resolved
  deriving Inhabited

/-- arm64 code runs only with a signature, and Intel Macs do without. -/
def Job.signed (j : Job) : Bool := j.options.signed.getD (j.arch != .x64)

namespace Job
variable {m : Type → Type} [Disk m]

private def readPatterns (files : List String) : m (List String) := do
  return (← files.mapM fun f => do return Options.patterns (← Disk.text f)).flatten

/-- Names that the command wants exported. -/
def exports (o : Options) : List String := (o.exported ++ o.reexported).filter Options.literal

/-- Names that the link needs whatever the objects say. -/
def roots (o : Options) : List String := (if o.kind == .program then [o.entry] else []) ++ o.wanted ++ exports o

/-- The aliases of the command line are symbols of an object without sections. -/
def aliasObject (arch : Arch) (p : Platform) (aliases : List (String × String)) : ObjectFile :=
  { path := "-alias", arch, platforms := [p], sections := #[], atoms := true, options := [], dataInCode := #[]
    symbols := aliases.toArray.map fun (target,name) =>
      { name, location := .alias target, value := 0, external := true, hidden := false, desc := 0 } }

/-- What a command names, before definitions are chosen. -/
structure Named where
  options : Options
  arch : Arch
  platform : Platform
  loader : List (String × Offered)
  inputs : Inputs

def Named.want (n : Named) : Wanted := ⟨n.arch,n.platform.id⟩

/-- Read the files on the command line. -/
def named (o : Options) (rules : Rules) : m Named := do
  let some arch := o.arch | Disk.fail "missing -arch"
  let some platform := o.platform | Disk.fail "missing -platform_version"
  -- An empty list still means that nothing else is exported.
  let exported := o.exported ++ (← readPatterns o.exportedFiles)
  let unexported := o.unexported ++ (← readPatterns o.unexportedFiles)
  let reexported ← readPatterns o.reexportedFiles
  let aliases := o.aliases ++ (← o.aliasFiles.mapM fun f => do Disk.lift (label f (Options.aliasList (← Disk.text f)))).flatten
  let o := { o with exported, unexported, reexported, aliases }
  let want : Wanted := ⟨arch,platform.id⟩
  let loader ← match o.loader with
    | some path => Inputs.loaderNames want path
    | none => pure []
  let mut inputs : Inputs := {}
  for q in o.requests do inputs ← inputs.add o platform want false q
  Disk.lift (require (!inputs.pools.isEmpty) "no object files")
  if !aliases.isEmpty then
    let own := ("-alias",[Candidate.new "-alias" (.ok (aliasObject arch platform aliases)) true 0])
    inputs := { inputs with pools := if rules.aliasFirst then #[own] ++ inputs.pools else inputs.pools.push own }
  return ⟨o,arch,platform,loader,inputs⟩

/-- An object's alias of `name` in the file at `path` gives way. The file only refers to the name then. -/
def gives (gone : List (String × String)) (path : String) (s : Symbol) : Symbol :=
  match s.location with
  | .alias _ => if gone.contains (path,s.name) then { s with location := .undefined } else s
  | _ => s

def _root_.MachoLink.Candidate.without (gone : List (String × String)) (c : Candidate) : Candidate :=
  let file := c.file.map fun f => { f with symbols := f.symbols.map (gives gone f.path) }
  { c with file, summary := match file with | .ok f => f.summary | .error _ => c.summary }

/-- Choose definitions among what a command names, without the aliases in `gone`. -/
def Named.choose (n : Named) (rules : Rules) (gone : List (String × String)) : m Job := do
  let inputs := if gone.isEmpty then n.inputs else { n.inputs with pools := n.inputs.pools.map fun p => (p.1,p.2.map (·.without gone)) }
  let (x,done) ← inputs.close.eager n.options n.platform n.want rules.passedLast 256 {}
  let (x,resolved) ← x.settle n.options n.platform n.want n.loader (roots n.options) rules 256 done {}
  let files ← Disk.lift (resolved.files.mapM ObjectFile.explicit)
  return ⟨n.options,n.arch,n.platform,x.linked,{ resolved with files }⟩

/-- What the link would be if aliases in objects were strong definitions, and the first of several strong definitions stood. -/
def Named.strongly (n : Named) (rules : Rules) : m Job := n.choose { rules with lax := true } []

/-- Whether an object has an alias. -/
def Named.renames (n : Named) : Bool := n.inputs.pools.any fun p => p.2.any fun c => c.path != "-alias" && (c.file.toOption.any fun f => f.symbols.any fun s => s.external && s.location matches .alias _)

/-- The aliases in objects that LLD passes over: to it they are as weak as their targets, and come after all other definitions. Another
definition of the name counts then, or a strong alias, or else the first one. `r` has them all as strong definitions. -/
def yields (r : Resolved) : List (String × String) :=
  let weak := fun target => match r.named target with
    | .global name => (r.chosen name).any fun c => c.claim.weak && c.claim.common.isNone
    | _ => false
  let external := r.files.toList.flatMap fun f => f.symbols.toList.filterMap fun s => if s.external then some (f.path,s) else none
  let aliases := external.filterMap fun (path,s) => match s.location with
    | .alias target => some (path,s.name,weak target)
    | _ => none
  -- Those of the command come first.
  let aliases := aliases.filter (·.1 == "-alias") ++ aliases.filter (·.1 != "-alias")
  let defined := external.filterMap fun (_,s) => match s.location with
    | .inside _ | .absolute => if aliases.any (·.2.1 == s.name) then some s.name else none
    | _ => none
  aliases.zipIdx.filterMap fun ((path,name,soft),i) =>
    let beaten := defined.contains name || (aliases.zipIdx.any fun ((_,other,soft'),k) => other == name && k != i && (!soft' || k < i))
    if soft && path != "-alias" && beaten then some (path,name) else none

/-- Find and read everything that a command asks for. To Apple's linkers, an alias in an object is a strong definition. -/
def read (o : Options) (rules : Rules := {}) : m Job := do
  let n ← named o rules
  if rules.aliasStrong || !n.renames then n.choose rules [] else do
    let j ← n.strongly rules
    n.choose rules (yields j.resolved)

end Job
end MachoLink
