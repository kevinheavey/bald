import LinkReferenceScriptCombine
import DynScriptPlan
import LinkObjects
import CoreLinkDisk
import LinkReferenceThin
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
  /-- Scripts that were read on the way to the inputs. -/
  scripts : Array String := #[]
  deriving Repr

/-- A path beginning with = or $SYSROOT lies in the target system. -/
def rooted (sysroot path : String) : String :=
  match path.dropPrefix? "=", path.dropPrefix? "$SYSROOT" with
  | some p, _ | _, some p => sysroot ++ p.toString
  | _, _ => path

def State.files (s : State) : List Argument :=
  (s.startup.toList.map (.file · {})) ++ s.inputs.toList

def target (name : String) : Option Nat :=
  match name with
  | "i386:x86-64" | "elf64-x86-64" => some 62
  | "i386:x64-32" | "elf32-x86-64" => some 0x1003e
  | "i386" | "elf32-i386" => some 3
  | "arm" | "elf32-littlearm" => some 40
  | "s390:64-bit" | "elf64-s390" => some 22
  | "m68k" | "elf32-m68k" => some 4
  | "sh" | "sh4" | "elf32-sh-linux" => some 42
  | "powerpc" | "powerpc:common" | "elf32-powerpc" => some 20
  | "sparc:v9" | "elf64-sparc" => some 43
  | "powerpc:common64" | "powerpc64" | "powerpc64le" | "elf64-powerpcle" => some 21
  | "loongarch" | "loongarch64" | "elf64-loongarch" => some 258
  | "aarch64" | "elf64-littleaarch64" => some 183
  | "riscv" | "riscv:rv64" | "elf64-littleriscv" => some 243
  | _ => none

def constrain (s : State) (name : String) : ResultOf State := do
  let some machine := target name | throw "unsupported script target"
  unless s.machine.all (· == machine) do throw "inconsistent script targets"
  return {s with machine := some machine}

def inputPath [Disk m] (dirs : List String) (name : String) (static fromScript : Bool) : m String := do
  if name.startsWith "-l" && name.length > 2 then
    return ← library dirs (name.drop 2).toString static
  if fromScript then return ← locate dirs name false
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

def words (src : String) : Option Script.Words := do
  let ps ← Script.lex src.length src.toList
  return (Script.chunks ps).toList.map String.join

/-- An input that is neither ELF nor an archive but plain text is a
library script, as in glibc's libc.so and libm.a. -/
def libraryScript [Disk m] (path : String) : m (Option String) := do
  let b ← Disk.read path
  if b.isEmpty || b.size > 65536 || b.data[0]? == some 0x7f || isArchive b || Thin.magic b ||
      b.data.contains 0 then return none
  return String.fromUTF8? b

/-- Whether a path lies in the sysroot, by its spelling. -/
def inside (sysroot path : String) : Bool :=
  let parts := fun (s : String) => (s.startsWith "/",(s.splitOn "/").filter fun x => x != "" && x != ".")
  let (root,above) := parts sysroot
  let (absolute,below) := parts path
  sysroot != "" && root == absolute && above.isPrefixOf below

/-- The path of a name in a library script. A script in the sysroot
names files of that system. A relative name can lie next to the script, and is
looked for there before the working directory and the search directories. -/
def scriptPath [Disk m] (s : State) (script name : String) (static : Bool) : m String := do
  if name.startsWith "-l" && name.length > 2 then
    return ← library s.dirs (name.drop 2).toString static
  if name.startsWith "=" then return rooted s.sysroot name
  if name.startsWith "/" then return if inside s.sysroot script then s.sysroot ++ name else name
  if let some dir := (System.FilePath.mk script).parent then
    let near := (dir / name).toString
    if ← Disk.present near then return near
  if ← Disk.present name then return name
  locate s.dirs name true

/-- Put the words of a file in place of each INCLUDE in a library script, and list the files. -/
def spliced [Disk m] (dirs : List String) : Nat → Script.Words → m (Script.Words × List String)
  | 0,_ => Disk.fail "script include depth exceeded"
  | fuel+1,ts => do
    let some i := ts.idxOf? "INCLUDE" | return (ts,[])
    let file::rest := ts.drop (i+1) | Disk.fail "missing INCLUDE filename"
    let path ← locate dirs (Script.unquote file) false
    let some more := words (← Disk.text path) | Disk.fail s!"unsupported syntax in script {path}"
    let (ts,paths) ← spliced dirs fuel (ts.take i ++ more ++ rest)
    return (ts,path::paths)

/-- Replace a library script by the inputs it names. GROUP keeps its own
search boundary, also when the script is itself part of a group. -/
def resolve [Disk m] : Nat → State → Flags → String → m (State × List Argument)
  | 0,_,_,path => Disk.fail s!"library script depth exceeded in {path}"
  | fuel+1,init,flags,path => do
    let some text ← libraryScript path | return (init,[.file path flags])
    let bad := fun {α : Type} (what : String) => (Disk.fail s!"{what} in library script {path}" : m α)
    let some tokens := words text | bad "unsupported syntax"
    let near := (System.FilePath.mk path).parent.toList.map (·.toString)
    let (tokens,more) ← spliced (init.dirs ++ near) 64 tokens
    let mut ts := tokens
    let mut s := {init with scripts := init.scripts.push path ++ more.toArray}
    let mut out := #[]
    for _ in tokens do
      match ts with
      | [] => break
      | ";" :: rest => ts := rest
      | t :: "(" :: rest =>
        let some args := Script.argument rest | bad s!"invalid {t} arguments"
        ts := args.right
        if t == "ASSERT" then
          -- An input can only state a constant here. Names have no value yet.
          let [value,",",message] := args.left | bad "unsupported ASSERT"
          let some n := value.toNat? | bad "unsupported ASSERT"
          if n == 0 then Disk.fail (Script.unquote message)
          continue
        let names ← arguments t args.left
        match t,names with
        | "SEARCH_DIR",[(d,_)] => s := {s with dirs := s.dirs ++ [rooted s.sysroot d]}
        | "INPUT",_ | "GROUP",_ =>
          let mut inner := #[]
          for (name,needed) in names do
            let flags := {flags with searched := true, asNeeded := flags.asNeeded || needed}
            let (next,xs) ← resolve fuel s flags (← scriptPath s path name flags.static)
            s := next
            inner := inner ++ xs.toArray
          out := if t == "GROUP" && !flags.whole then out.push (.group inner.toList) else out ++ inner
        | "OUTPUT_FORMAT",_ | "OUTPUT_ARCH",_ | "TARGET",_ => s ← constraint s t (names.map Prod.fst)
        | _,_ => bad s!"unsupported command {t}"
      | t :: _ => bad s!"unsupported command {t}"
    return (s,out.toList)

def scriptDepth : Nat := 64

mutual
def State.expand [Disk m] (s : State) (fromScript : Bool) : Argument → m (State × List Argument)
  | .file name flags => do
    resolve scriptDepth s (searched name flags) (← inputPath s.dirs name flags.static fromScript)
  | .group items => do
    let (s,xs) ← s.expandAll fromScript items
    return (s,[.group xs])
  | .lib items => do
    let (s,xs) ← s.expandAll fromScript items
    return (s,[.lib xs])
def State.expandAll [Disk m] (s : State) (fromScript : Bool) : List Argument → m (State × List Argument)
  | [] => return (s,[])
  | x :: xs => do
    let (s,ys) ← s.expand fromScript x
    let (s,zs) ← s.expandAll fromScript xs
    return (s,ys ++ zs)
end

def State.add [Disk m] (s : State) (a : Argument) (fromScript : Bool) : m State := do
  let (s,xs) ← s.expand fromScript a
  return {s with inputs := s.inputs ++ xs.toArray}

def applyDirective [Disk m] (s : State) (flags : Flags) (t : String) (args : Script.Words) : m State := do
  let names ← arguments t args
  let files := names.map fun (name,needed) =>
    Argument.file name {flags with asNeeded := flags.asNeeded || needed}
  match t,names with
  | "SEARCH_DIR",[(d,_)] => return {s with dirs := s.dirs ++ [rooted s.sysroot d]}
  | "INPUT",_ => files.foldlM (fun acc x => acc.add x true) s
  | "GROUP",_ =>
    if flags.whole then return ← files.foldlM (fun acc x => acc.add x true) s
    s.add (.group files) true
  | "STARTUP",[(name,_)] =>
    if s.startup.isSome then Disk.fail "duplicate STARTUP"
    return {s with startup := some (← inputPath s.dirs name flags.static true)}
  | "OUTPUT_ARCH",_ | "TARGET",_ | "OUTPUT_FORMAT",_ => constraint s t (names.map Prod.fst)
  | _,_ => Disk.fail s!"invalid {t} arguments"

/-- A file may appear again once its expansion has finished. Use the
canonical path only for cycle detection, keeping the original spelling
of object files for later file-qualified section matches. -/
def expand [Disk m] : Nat → List String → State → String → Flags → m (State × Script.Words)
  | 0,_,_,_,_ => Disk.fail "script include depth exceeded"
  | fuel+1,active,init,name,flags => do
    let parent := (active.head?.bind fun p => (System.FilePath.mk p).parent).toList.map (·.toString)
    let path ← locate (init.dirs ++ parent) name false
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

def read [Disk m] (dirs : List String) (sysroot : String) (items : List Item) : m (State × Option String) := do
  let mut s : State := {dirs,sysroot}
  let mut src := #[]
  for item in items do
    match item with
    | .input input => s ← s.add input false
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
