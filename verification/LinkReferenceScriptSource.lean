import LinkReferenceScriptCombine
import DynScriptPlan
import LinkObjects
import LinkReferenceThin

/-! Resolve the input-producing part of a script in argument order.
Expand INCLUDE at its lexical position, including inside a SECTIONS body.
Only the resulting script text enters the placement interpreter. -/
namespace LinkReference.ScriptSource
open Relr.Dynamic LinkObjects

inductive Argument where
  | file (path : String) (whole : Bool)
  | group (items : List Argument)
  deriving Repr

mutual
def Argument.paths : Argument → List String
  | .file path _ => [path]
  | .group xs => pathsOf xs
def pathsOf : List Argument → List String
  | [] => []
  | x :: xs => x.paths ++ pathsOf xs
end

inductive Item where
  | input (argument : Argument)
  | literal (path : String) (whole : Bool)
  | script (path : String) (whole : Bool)

structure State where
  dirs : List String := []
  inputs : Array Argument := #[]
  startup : Option String := none
  machine : Option Nat := none
  deriving Repr

def State.files (s : State) : List Argument :=
  (s.startup.toList.map (.file · false)) ++ s.inputs.toList

def target (name : String) : Option Nat :=
  match name with
  | "i386:x86-64" | "elf64-x86-64" => some 62
  | "powerpc:common64" | "powerpc64" | "powerpc64le" | "elf64-powerpcle" => some 21
  | "loongarch" | "loongarch64" | "elf64-loongarch" => some 258
  | "aarch64" | "elf64-littleaarch64" => some 183
  | "riscv" | "riscv:rv64" | "elf64-littleriscv" => some 243
  | _ => none

def constrain (s : State) (name : String) : ResultOf State := do
  let some machine := target name | throw "unsupported script target"
  unless s.machine.all (· == machine) do throw "inconsistent script targets"
  return {s with machine := some machine}

/-- Bare paths are tried as written. Explicit library requests search
the supplied directories and choose only static archives. -/
def locate (dirs : List String) (name : String) (library : Bool) : IO String := do
  if name.isEmpty || name.contains '\x00' then throw (IO.userError "invalid script filename")
  let p := System.FilePath.mk name
  if !library || p.isAbsolute then
    if ← p.pathExists then return name
  if !p.isAbsolute then
    for d in dirs do
      let path := System.FilePath.mk d / p
      if ← path.pathExists then return path.toString
  throw (IO.userError s!"missing linker input {name}")

def inputPath (dirs : List String) (name : String) (fromScript : Bool) : IO String := do
  if name.startsWith "-l:" then return ← locate dirs (name.drop 3).toString true
  if name.startsWith "-l" && name.length > 2 then
    return ← locate dirs ("lib" ++ (name.drop 2).toString ++ ".a") true
  if fromScript then return ← locate dirs name false
  return name

def directive (t : String) := ["SEARCH_DIR","INPUT","GROUP","STARTUP","OUTPUT_FORMAT",
    "OUTPUT_ARCH","TARGET"].contains t

/-- Remove the separators. Archives only supply members on demand, so
AS_NEEDED changes nothing about a static library. -/
def arguments (t : String) (args : Script.Words) : IO (List String) := do
  if args.head? == some "," || args.getLast? == some "," ||
      (args.zip args.tail).any (fun (a,b) => a == "," && b == ",") then
    throw (IO.userError s!"invalid {t} arguments")
  let mut out := #[]
  let mut ts := args.filter (· != ",")
  let mut inner := false
  for _ in args do
    match ts with
    | "AS_NEEDED" :: "(" :: rest =>
      if inner || !["INPUT","GROUP"].contains t then throw (IO.userError s!"invalid {t} arguments")
      inner := true
      ts := rest
    | ")" :: rest =>
      if !inner then throw (IO.userError s!"invalid {t} arguments")
      inner := false
      ts := rest
    | name :: rest =>
      out := out.push (Script.unquote name)
      ts := rest
    | [] => break
  if out.isEmpty then throw (IO.userError s!"invalid {t} arguments")
  return out.toList

def constraint (s : State) (t : String) : List String → IO State
  | [name] =>
    if t == "OUTPUT_ARCH" then
      if name.startsWith "elf" then throw (IO.userError "invalid OUTPUT_ARCH")
      else IO.ofExcept (constrain s name)
    else if !name.startsWith "elf" then throw (IO.userError "invalid script format")
    else IO.ofExcept (constrain s name)
  | [name,_,_] =>
    if t != "OUTPUT_FORMAT" then throw (IO.userError s!"invalid {t} arguments")
    else if !name.startsWith "elf" then throw (IO.userError "invalid script format")
    else IO.ofExcept (constrain s name)
  | _ => throw (IO.userError s!"invalid {t} arguments")

def words (src : String) : Option Script.Words := do
  let ps ← Script.lex src.length src.toList
  return (Script.chunks ps).toList.map String.join

/-- An input that is neither ELF nor an archive but plain text is a
library script, as in glibc's libm.a. -/
def libraryScript (path : String) : IO (Option String) := do
  let magic ← IO.FS.withFile path .read fun h => h.read 8
  if magic.isEmpty || magic.data[0]? == some 0x7f || LinkReference.isArchive magic || LinkReference.Thin.magic magic then return none
  let b ← IO.FS.readBinFile path
  if b.data.contains 0 then return none
  return String.fromUTF8? b

/-- Replace a library script by the inputs it names. GROUP keeps its own
search boundary, also when the script is itself part of a group. -/
def resolve : Nat → State → Bool → String → IO (State × List Argument)
  | 0,_,_,path => throw (IO.userError s!"library script depth exceeded in {path}")
  | fuel+1,init,whole,path => do
    let some text ← libraryScript path | return (init,[.file path whole])
    let bad := fun {α : Type} (what : String) => (throw (IO.userError s!"{what} in library script {path}") : IO α)
    let some tokens := words text | bad "unsupported syntax"
    let mut ts := tokens
    let mut s := init
    let mut out := #[]
    for _ in tokens do
      match ts with
      | [] => break
      | ";" :: rest => ts := rest
      | t :: "(" :: rest =>
        let some args := Script.argument rest | bad s!"invalid {t} arguments"
        ts := args.right
        let names ← arguments t args.left
        match t,names with
        | "SEARCH_DIR",[d] => s := {s with dirs := s.dirs ++ [d]}
        | "INPUT",_ | "GROUP",_ =>
          let mut inner := #[]
          for name in names do
            let (next,xs) ← resolve fuel s whole (← inputPath s.dirs name true)
            s := next
            inner := inner ++ xs.toArray
          out := if t == "GROUP" && !whole then out.push (.group inner.toList) else out ++ inner
        | "OUTPUT_FORMAT",_ | "OUTPUT_ARCH",_ | "TARGET",_ => s ← constraint s t names
        | _,_ => bad s!"unsupported command {t}"
      | t :: _ => bad s!"unsupported command {t}"
    return (s,out.toList)

def scriptDepth : Nat := 64

mutual
def State.expand (s : State) (fromScript : Bool) : Argument → IO (State × List Argument)
  | .file name whole => do resolve scriptDepth s whole (← inputPath s.dirs name fromScript)
  | .group items => do
    let (s,xs) ← s.expandAll fromScript items
    return (s,[.group xs])
def State.expandAll (s : State) (fromScript : Bool) : List Argument → IO (State × List Argument)
  | [] => return (s,[])
  | x :: xs => do
    let (s,ys) ← s.expand fromScript x
    let (s,zs) ← s.expandAll fromScript xs
    return (s,ys ++ zs)
end

def State.add (s : State) (a : Argument) (fromScript : Bool) : IO State := do
  let (s,xs) ← s.expand fromScript a
  return {s with inputs := s.inputs ++ xs.toArray}

def applyDirective (s : State) (whole : Bool) (t : String) (args : Script.Words) : IO State := do
  let names ← arguments t args
  match t,names with
  | "SEARCH_DIR",[d] => return {s with dirs := s.dirs ++ [d]}
  | "INPUT",_ => names.foldlM (fun acc path => acc.add (.file path whole) true) s
  | "GROUP",_ =>
    if whole then return ← names.foldlM (fun acc path => acc.add (.file path true) true) s
    s.add (.group (names.map (.file · false))) true
  | "STARTUP",[name] =>
    if s.startup.isSome then throw (IO.userError "duplicate STARTUP")
    return {s with startup := some (← inputPath s.dirs name true)}
  | "OUTPUT_ARCH",_ | "TARGET",_ | "OUTPUT_FORMAT",_ => constraint s t names
  | _,_ => throw (IO.userError s!"invalid {t} arguments")

/-- A file may appear again once its expansion has finished. Use the
canonical path only for cycle detection, keeping the original spelling
of object files for later file-qualified section matches. -/
def expand : Nat → List System.FilePath → State → String → Bool → IO (State × Script.Words)
  | 0,_,_,_,_ => throw (IO.userError "script include depth exceeded")
  | fuel+1,active,init,name,whole => do
    let parent := (active.head?.bind (·.parent)).toList.map (·.toString)
    let path ← locate (init.dirs ++ parent) name false
    let key ← IO.FS.realPath path
    if active.contains key then throw (IO.userError s!"cyclic script INCLUDE {name}")
    let some tokens := words (← IO.FS.readFile path) | throw (IO.userError "unsupported script")
    let mut ts := tokens
    let mut s := init
    let mut out := #[]
    for _ in [0:tokens.length] do
      let t::tail := ts | break
      ts := tail
      if t == "INCLUDE" then
        let file::next := ts | throw (IO.userError "missing INCLUDE filename")
        let (nextState,body) ← expand fuel (key::active) s (Script.unquote file) whole
        s := nextState
        out := out ++ body.toArray
        ts := next
      else if directive t && ts.head? == some "(" then
        let some args := Script.argument ts.tail | throw (IO.userError s!"invalid {t} arguments")
        s ← applyDirective s whole t args.left
        ts := args.right
      else
        out := out.push t
        continue
      if ts.head? == some ";" then ts := ts.tail
    return (s,out.toList)

def read (dirs : List String) (items : List Item) : IO (State × Option String) := do
  let mut s : State := {dirs}
  let mut src := #[]
  for item in items do
    match item with
    | .input input => s ← s.add input false
    | .literal path whole =>
      let (next,xs) ← resolve scriptDepth s whole path
      s := {next with inputs := next.inputs ++ xs.toArray}
    | .script path whole =>
      let (state,ts) ← expand 64 [] s path whole
      s := state
      src := src ++ ts.toArray
  return (s,if src.isEmpty then none else some (String.intercalate " " src.toList))

theorem startup_first {s : State} {path : String} (ok : s.startup = some path) :
    s.files = .file path false :: s.inputs.toList := by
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
