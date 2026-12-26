import LinkReferenceScriptCombine
import LinkReferenceLibraryScript
import LinkReferenceSearch

/-! Resolve the input-producing part of a script in argument order.
Expand INCLUDE at its lexical position, including inside a SECTIONS body.
Only the resulting script text enters the placement interpreter. -/
namespace LinkReference.ScriptSource
open CoreLink (Disk)
open Relr.Dynamic LinkObjects

/-- The input settings in force at one position of the command line. -/
structure Flags where
  whole : Bool := false
  asNeeded : Bool := false
  /-- Look for archives only when resolving -l names. -/
  static : Bool := false
  /-- The file was found by a -l search rather than named directly. -/
  searched : Bool := false
  /-- The libraries that this one needs can define names for the program, which then needs them too. -/
  copyNeeded : Bool := false
  deriving Repr, DecidableEq

inductive Argument where
  | file (path : String) (flags : Flags)
  | group (items : List Argument)
  /-- Objects between --start-lib and --end-lib act as an archive. -/
  | lib (items : List Argument)
  deriving Repr

mutual
/-- The files in link order, whatever their nesting. -/
def Argument.files : Argument → List (String × Flags)
  | .file path flags => [(path,flags)]
  | .group xs | .lib xs => filesOf xs
def filesOf : List Argument → List (String × Flags)
  | [] => []
  | x :: xs => x.files ++ filesOf xs
end

def pathsOf (xs : List Argument) : List String := (filesOf xs).map Prod.fst

inductive Item where
  | input (argument : Argument)
  | script (path : String) (flags : Flags)

structure State where
  dirs : List String := []
  /-- The target system's root, for absolute names in library scripts. -/
  sysroot : String := ""
  inputs : Array Argument := #[]
  startup : Option String := none
  machine : Option Nat := none
  /-- Libraries for other machines are passed over. -/
  wanted : SystemLink.Machine := .x86
  /-- `-nostdlib`: scripts add no directories. -/
  closed : Bool := false
  /-- LLD's `--chroot`. -/
  chroot : String := ""
  /-- Scripts that were read on the way to the inputs. -/
  scripts : Array String := #[]
  deriving Repr

/-- A path beginning with = or $SYSROOT lies in the target system. GNU ld replaces them in the name after -l too. -/
def rooted (sysroot path : String) : String :=
  match path.dropPrefix? "=", path.dropPrefix? "$SYSROOT" with
  | some p, _ | _, some p => sysroot ++ p.toString
  | _, _ => path

/-- The file that LLD reads for a path: `--chroot` stands in front of an absolute one. LLD looks for files in directories without it. -/
def below (chroot path : String) : String := if path.startsWith "/" then chroot ++ path else path

def State.files (s : State) : List Argument :=
  (s.startup.toList.map (.file · {})) ++ s.inputs.toList

def constrain (s : State) (name : String) : ResultOf State := do
  let some machine := target name | throw "unsupported script target"
  unless s.machine.all (· == machine) do throw "inconsistent script targets"
  return {s with machine := some machine}

def State.suits [Disk m] (s : State) : String → m Bool := LinkReference.ScriptSource.suits s.wanted

def inputPath [Disk m] (s : State) (name : String) (static fromScript : Bool) : m String := do
  -- A script can name a file `-l`. On the command line, that is a library without a name.
  if name.startsWith "-l" && (name.length > 2 || !fromScript) then
    return ← library s.suits s.dirs (rooted s.sysroot (name.drop 2).toString) static
  if fromScript then return ← locate s.suits s.dirs name false
  return name

def searched (name : String) (flags : Flags) : Flags :=
  {flags with searched := flags.searched || name.startsWith "-l"}

def directive (t : String) := ["SEARCH_DIR","INPUT","GROUP","STARTUP","OUTPUT_FORMAT",
    "OUTPUT_ARCH","TARGET"].contains t

/-- Remove the separators and mark the names inside AS_NEEDED. That
matters only for shared libraries, since archives always supply members
on demand. -/
def arguments [Disk m] (t : String) (args : Script.Words) : m (List (String × Bool)) := do
  if args.head? == some "," || args.getLast? == some "," ||
      (args.zip args.tail).any (fun (a,b) => a == "," && b == ",") then
    Disk.fail s!"invalid {t} arguments"
  let mut out := #[]
  let mut ts := args.filter (· != ",")
  let mut inner := false
  for _ in args do
    match ts with
    | "AS_NEEDED" :: "(" :: rest =>
      if inner || !["INPUT","GROUP"].contains t then Disk.fail s!"invalid {t} arguments"
      inner := true
      ts := rest
    | ")" :: rest =>
      if !inner then Disk.fail s!"invalid {t} arguments"
      inner := false
      ts := rest
    | name :: rest =>
      out := out.push (Script.unquote name,inner)
      ts := rest
    | [] => break
  if out.isEmpty then Disk.fail s!"invalid {t} arguments"
  return out.toList

def constraint [Disk m] (s : State) (t : String) (names : List String) : m State := do
  match t,names with
  | "OUTPUT_ARCH",[name] =>
    if name.startsWith "elf" then Disk.fail "invalid OUTPUT_ARCH"
    Disk.lift (constrain s name)
  | "TARGET",[name] | "OUTPUT_FORMAT",[name] | "OUTPUT_FORMAT",[name,_,_] =>
    if !name.startsWith "elf" then Disk.fail "invalid script format"
    Disk.lift (constrain s name)
  | _,_ => Disk.fail s!"invalid {t} arguments"

/-- Whether a path lies in the sysroot. Both are canonical. -/
def inside (sysroot path : String) : Bool :=
  let parts := fun (s : String) => (s.startsWith "/",(s.splitOn "/").filter fun x => x != "" && x != ".")
  let (root,above) := parts sysroot
  let (absolute,below) := parts path
  sysroot != "" && root == absolute && above.isPrefixOf below

/-- Where GNU ld looks for the files of a script: the script's path up to the slashes in front of its name. Without
any it is the working directory, also for a script in the root directory. -/
def besides (script : String) : String :=
  match (script.toList.reverse.dropWhile (· != '/')).dropWhile (· == '/') with
  | [] => "."
  | cs => String.ofList cs.reverse

/-- The path of a name in a library script. A script in the sysroot
names files of that system. A relative name can lie next to the script, and is
looked for there before the working directory and the search directories.
A name in quotes is a file, also if it starts with -l. -/
def scriptPath [Disk m] (s : State) (script name : String) (quoted static : Bool) : m String := do
  if !quoted && name.startsWith "-l" then
    return ← library s.suits s.dirs (rooted s.sysroot (name.drop 2).toString) static
  if name.startsWith "=" || name.startsWith "$SYSROOT" then
    let path := rooted s.sysroot name
    -- GNU ld looks for a relative one next to itself.
    if path.startsWith "/" then return path
    Disk.fail s!"relative path {path} below the sysroot"
  if name.startsWith "/" then
    if s.sysroot == "" then return name
    let root ← Disk.canonical s.sysroot
    let script ← Disk.canonical script
    return if inside root script then s.sysroot ++ name else name
  let near := besides script ++ "/" ++ name
  if ← usable s.suits near then return near
  if ← usable s.suits name then return name
  locate s.suits s.dirs name true

def libraryWords (text : String) : Option (List LibraryScript.Token) :=
  LibraryScript.tokens text.utf8ByteSize 0 text.toUTF8.data.toList

/-- The reference and the translated reader share the literal grammar. Validators may
also reduce checked constant conditions before decoding the same commands. -/
abbrev LibraryLexer := String → Option (List LibraryScript.Token)

/-- The most scripts of a link. A few files could name each other many times. -/
def scriptFiles : Nat := 1000

/-- Read the commands of a library script and of the files that it includes. GNU ld reads all of them before it opens
the files that they name. The directory of SEARCH_DIR counts from there on, also for the next INCLUDE. With `-nostdlib` it
does not count. GNU ld does not look for an INCLUDE next to the script. -/
def gather [Disk m] : Nat → State → List LibraryScript.Command → optParam LibraryLexer libraryWords → m (State × List LibraryScript.Command)
  | 0,_,_,_ => Disk.fail "script include depth exceeded"
  | fuel+1,s,cs,lex => cs.foldlM (init := (s,[])) fun (s,out) c =>
    match c with
    | .dir path => return ({s with dirs := s.dirs ++ if s.closed then [] else [rooted s.sysroot path]},out)
    | .include name => do
      if scriptFiles ≤ s.scripts.size then Disk.fail s!"too many scripts: {name}"
      let path := below s.chroot (← locate (fun _ => pure true) s.dirs name false)
      let some tokens := lex (← Disk.text path) | Disk.fail s!"unsupported syntax in script {path}"
      let some cs := LibraryScript.commands tokens.length tokens | Disk.fail s!"unsupported command in script {path}"
      let (s,more) ← gather fuel {s with scripts := s.scripts.push path} cs lex
      return (s,out ++ more)
    | c => return (s,out ++ [c])

/-- Replace a library script by the inputs it names. GROUP keeps its own
search boundary, also when the script is itself part of a group. -/
def resolve [Disk m] : Nat → State → Flags → String → optParam LibraryLexer libraryWords → m (State × List Argument)
  | 0,_,_,path,_ => Disk.fail s!"library script depth exceeded in {path}"
  | fuel+1,init,flags,path,lex => do
    let path := below init.chroot path
    let some text ← libraryScript path | return (init,[.file path flags])
    let bad := fun {α : Type} (what : String) => (Disk.fail s!"{what} in library script {path}" : m α)
    if scriptFiles ≤ init.scripts.size then bad "too many files"
    let some tokens := lex text | bad "unsupported syntax"
    let some commands := LibraryScript.commands tokens.length tokens | bad "unsupported command"
    let (start,commands) ← gather 64 {init with scripts := init.scripts.push path} commands lex
    let mut s := start
    let mut out := #[]
    for command in commands do
      match command with
      | .files group names =>
        let mut inner := #[]
        for name in names do
          let flags := {flags with searched := true, asNeeded := flags.asNeeded || name.needed}
          let (next,xs) ← resolve fuel s flags (← scriptPath s path name.text name.quoted flags.static) lex
          s := next
          inner := inner ++ xs.toArray
        out := if group && !flags.whole then out.push (.group inner.toList) else out ++ inner
      | .format names =>
        -- GNU ld ignores the format of a script for another machine.
        if !names.head?.any (fitsName s.wanted) then bad "another machine's OUTPUT_FORMAT"
        s ← constraint s "OUTPUT_FORMAT" names
      | .arch name =>
        if target name != some s.wanted.key then bad "another machine's OUTPUT_ARCH"
        s ← constraint s "OUTPUT_ARCH" [name]
      | .target name =>
        if !fitsName s.wanted name then bad "another machine's TARGET"
        s ← constraint s "TARGET" [name]
      | .assert holds message => if !holds then Disk.fail message
      | .dir _ | .include _ => pure ()
    return (s,out.toList)

def scriptDepth : Nat := 64

mutual
def State.expand [Disk m] (s : State) (fromScript : Bool) : Argument → optParam LibraryLexer libraryWords → m (State × List Argument)
  | .file name flags,lex => do
    resolve scriptDepth s (searched name flags) (← inputPath s name flags.static fromScript) lex
  | .group items,lex => do
    let (s,xs) ← s.expandAll fromScript items lex
    return (s,[.group xs])
  | .lib items,lex => do
    let (s,xs) ← s.expandAll fromScript items lex
    return (s,[.lib xs])
def State.expandAll [Disk m] (s : State) (fromScript : Bool) : List Argument → optParam LibraryLexer libraryWords → m (State × List Argument)
  | [],_ => return (s,[])
  | x :: xs,lex => do
    let (s,ys) ← s.expand fromScript x lex
    let (s,zs) ← s.expandAll fromScript xs lex
    return (s,ys ++ zs)
end

def State.add [Disk m] (s : State) (a : Argument) (fromScript : Bool) (lex : LibraryLexer := libraryWords) : m State := do
  let (s,xs) ← s.expand fromScript a lex
  return {s with inputs := s.inputs ++ xs.toArray}

def applyDirective [Disk m] (s : State) (flags : Flags) (t : String) (args : Script.Words) : m State := do
  let names ← arguments t args
  let files := names.map fun (name,needed) =>
    Argument.file name {flags with asNeeded := flags.asNeeded || needed}
  match t,names with
  | "SEARCH_DIR",[(d,_)] => return {s with dirs := s.dirs ++ if s.closed then [] else [rooted s.sysroot d]}
  | "INPUT",_ => files.foldlM (fun acc x => acc.add x true) s
  | "GROUP",_ =>
    if flags.whole then return ← files.foldlM (fun acc x => acc.add x true) s
    s.add (.group files) true
  | "STARTUP",[(name,_)] =>
    if s.startup.isSome then Disk.fail "duplicate STARTUP"
    return {s with startup := some (← inputPath s name flags.static true)}
  | "OUTPUT_ARCH",_ | "TARGET",_ | "OUTPUT_FORMAT",_ =>
    let s ← constraint s t (names.map Prod.fst)
    return {s with wanted := (s.machine.bind SystemLink.Machine.ofCode).getD s.wanted}
  | _,_ => Disk.fail s!"invalid {t} arguments"

/-- A file may appear again once its expansion has finished. Use the
canonical path only for cycle detection, keeping the original spelling
of object files for later file-qualified section matches. -/
def expand [Disk m] : Nat → List String → State → String → Flags → m (State × Script.Words)
  | 0,_,_,_,_ => Disk.fail "script include depth exceeded"
  | fuel+1,active,init,name,flags => do
    let path ← locate (fun _ => pure true) init.dirs name false
    let path := below init.chroot path
    let key ← Disk.canonical path
    if active.contains key then Disk.fail s!"cyclic script INCLUDE {name}"
    let some tokens := words (← Disk.text path) | Disk.fail "unsupported script"
    let mut ts := tokens
    let mut s := {init with scripts := init.scripts.push path}
    let mut out := #[]
    for _ in [0:tokens.length] do
      let t::tail := ts | break
      ts := tail
      if t == "INCLUDE" then
        let file::next := ts | Disk.fail "missing INCLUDE filename"
        let (nextState,body) ← expand fuel (key::active) s (Script.unquote file) flags
        s := nextState
        out := out ++ body.toArray
        ts := next
      else if directive t && ts.head? == some "(" then
        let some args := Script.argument ts.tail | Disk.fail s!"invalid {t} arguments"
        s ← applyDirective s flags t args.left
        ts := args.right
      else
        out := out.push t
        continue
      if ts.head? == some ";" then ts := ts.tail
    return (s,out.toList)

def read [Disk m] (wanted : SystemLink.Machine) (dirs : List String) (sysroot : String) (closed : Bool) (items : List Item) (chroot : String := "")
    (lex : LibraryLexer := libraryWords) :
    m (State × Option String) := do
  let mut s : State := {dirs,sysroot,wanted,closed,chroot}
  let mut src := #[]
  for item in items do
    match item with
    | .input input => s ← s.add input false lex
    | .script path flags =>
      let (state,ts) ← expand 64 [] s path flags
      s := state
      src := src ++ ts.toArray
  return (s,if src.isEmpty then none else some (String.intercalate " " src.toList))

theorem startup_first {s : State} {path : String} (ok : s.startup = some path) :
    s.files = .file path {} :: s.inputs.toList := by
  simp [State.files,ok]

theorem target_agreement {s t : State} {name : String} (ok : constrain s name = .ok t) :
    ∃ n, target name = some n ∧ t.machine = some n ∧ ∀ m ∈ s.machine, m = n := by
  cases hit : target name with
  | none => simp [constrain,hit] at ok
  | some n =>
    cases old : s.machine with
    | none =>
      simp [constrain,hit,old,pure,Except.pure] at ok
      cases ok
      exact ⟨n,rfl,rfl,by simp⟩
    | some m =>
      by_cases h : m = n
      · simp [constrain,hit,old,h,pure,Except.pure] at ok
        cases ok
        exact ⟨n,rfl,rfl,by simp [h]⟩
      · simp [constrain,hit,old,h,Functor.map,Except.map] at ok

end LinkReference.ScriptSource
