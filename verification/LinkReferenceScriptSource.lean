import LinkReferenceScriptCombine
import DynScriptPlan
import LinkObjects

/-! Resolve the input-producing part of a script in argument order.
Expand INCLUDE at its lexical position, including inside a SECTIONS body.
Only the resulting script text enters the placement interpreter. -/
namespace LinkReference.ScriptSource
open Relr.Dynamic LinkObjects

inductive Argument where
  | file (path : String) (whole : Bool)
  | group (files : List (String × Bool))
  deriving Repr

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

def State.add (s : State) (a : Argument) (fromScript : Bool) : IO State := do
  let input ← match a with
    | .file name whole => do
      pure (Argument.file (← inputPath s.dirs name fromScript) whole)
    | .group names => do
      let paths ← names.mapM fun (name,whole) => do
        return (← inputPath s.dirs name fromScript,whole)
      pure (.group paths)
  return {s with inputs := s.inputs.push input}

def directive (t : String) := ["SEARCH_DIR","INPUT","GROUP","STARTUP","OUTPUT_FORMAT",
    "OUTPUT_ARCH","TARGET"].contains t

def applyDirective (s : State) (whole : Bool) (t : String) (args : Script.Words) : IO State := do
  let names := (args.filter (· != ",")).map Script.unquote
  if names.isEmpty || args.head? == some "," || args.getLast? == some "," ||
      (args.zip args.tail).any (fun (a,b) => a == "," && b == ",") then
    throw (IO.userError s!"invalid {t} arguments")
  match t,names with
  | "SEARCH_DIR",[d] => return {s with dirs := s.dirs ++ [d]}
  | "INPUT",_ => names.foldlM (fun acc path => acc.add (.file path whole) true) s
  | "GROUP",_ =>
    if whole then return ← names.foldlM (fun acc path => acc.add (.file path true) true) s
    s.add (.group (names.map (·,false))) true
  | "STARTUP",[name] =>
    if s.startup.isSome then throw (IO.userError "duplicate STARTUP")
    return {s with startup := some (← inputPath s.dirs name true)}
  | "OUTPUT_ARCH",[name] =>
    if name.startsWith "elf" then throw (IO.userError "invalid OUTPUT_ARCH")
    IO.ofExcept (constrain s name)
  | "TARGET",[name] | "OUTPUT_FORMAT",[name] | "OUTPUT_FORMAT",[name,_,_] =>
    if !name.startsWith "elf" then throw (IO.userError "invalid script format")
    IO.ofExcept (constrain s name)
  | _,_ => throw (IO.userError s!"invalid {t} arguments")

def words (src : String) : Option Script.Words := do
  let ps ← Script.lex src.length src.toList
  return (Script.chunks ps).toList.map String.join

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
    | .literal path whole => s := {s with inputs := s.inputs.push (.file path whole)}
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
