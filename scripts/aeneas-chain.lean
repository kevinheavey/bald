module
public meta import Lean
meta import all Lean.Meta.Match.Match
meta import all Lean.Meta.Constructions.SparseCasesOn

/-!
Check several Lean files in one process, each as if it imported the ones before it.
Importing Aeneas takes about a second, which this spends once.

`#check_files "A" "B?" "C~" #unused "C:theorem"` checks `A.lean`, `B.lean` and
`C.lean`. Each has its own options, namespaces and local attributes, but not
its own private names. `A!` is instead an imported module. `?` keeps the declarations of a file from the ones after
it, and `~` lets a file have warnings. Checking stops at the first file with
an error, with the message `stopped at NAME`.

Without an error, it then prints a line `unused C:theorem FILE FIRST LAST` for every
theorem of these files that the named one uses neither directly nor through
another one, with the lines of its declaration. With `#unused`, a file may also
use only declarations of the files that it imports.
-/

open Lean Elab Command

public meta section

/-- The constants that `info` mentions, with those of its proof. -/
def mentioned (info : ConstantInfo) : Array Name :=
  info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

/-- The lines of each theorem that `root` does not rest on. -/
def unusedBy (env : Environment) (home : NameMap Name) (own : Array (Name × Name)) (root : Name) :
    CommandElabM (Array (Name × Nat × Nat)) := do
  let mut used : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if used.contains n || !home.contains n then continue
    used := used.insert n
    if let some info := env.find? n then todo := todo ++ mentioned info
  let mut needed : Array (Name × Nat × Nat) := #[]
  let mut unused : Array (Name × Nat × Nat) := #[]
  for (n, file) in own do
    let some r ← findDeclarationRanges? n | continue
    let entry := (file, r.range.pos.line, r.range.endPos.line)
    if used.contains n || !(env.find? n matches some (.thmInfo _)) then
      needed := needed.push entry
    else if !unused.contains entry then
      unused := unused.push entry
  -- One command can declare several constants.
  return unused.filter fun (file, first, last) =>
    !needed.any fun (m, a, b) => m == file && a ≤ last && first ≤ b

/-- Forget what Lean reuses inside a file and builds again in the next one. A proof can
depend on whether the `match` of its statement is the one of the code. -/
def forget (env : Environment) : Environment :=
  let env := Meta.Match.matcherExt.setState env {}
  let env := Meta.sparseCasesOnCacheExt.setState (log := .unlogged) env {}
  Meta.auxLemmasExt.setState env {}

syntax (name := checkFiles) "#check_files " str+ (" #unused " str*)? : command

@[command_elab checkFiles]
def elabCheckFiles : CommandElab := fun stx => do
  let strings (stx : Syntax) := stx.getArgs.filterMap (·.isStrLit?)
  let report := !stx[2].isNone
  let extensions ← scopedEnvExtensionsRef.get
  let mut env ← getEnv
  let mut home : NameMap Name := {}
  let mut own : Array (Name × Name) := #[]
  let mut visible : NameMap NameSet := {}
  for arg in strings stx[1] do
    if arg.endsWith "!" then
      let name := (arg.dropEnd 1).toName
      let some i := env.getModuleIdx? name | throwError "{name} is not imported"
      for n in env.header.moduleData[i]!.constNames do
        home := home.insert n name
        own := own.push (n, name)
      continue
    let name := (arg.dropEndWhile fun c => c == '?' || c == '~').toString
    let path := s!"{name}.lean"
    let input := Parser.mkInputContext (← IO.FS.readFile path) path
    let (header, state, _) ← Parser.parseHeader input
    -- This linter finds declarations by line, and so also those of the files before.
    let options := ({} : Options).setBool `warningAsError (!arg.endsWith "~") |>.setBool `linter.dupNamespace false
    let start := mkState (extensions.foldl (fun env ext => ext.pushScope env) env) {} options
    let done := (← IO.processCommands input state start).commandState
    for message in done.messages.toList do
      IO.print (← message.toString)
    if done.messages.hasErrors then throwError "stopped at {name}"
    if arg.endsWith "?" then continue
    env := forget <| extensions.foldl (fun env ext => ext.popScope env) done.env
    unless report do continue
    visible := visible.insert name.toName <| (headerToImports header).foldl (init := {name.toName}) fun all i =>
      (visible.find? i.module).getD {} |>.foldl (·.insert ·) all
    let new := env.constants.foldStage2 (fun new n _ => if home.contains n then new else new.push n) #[]
    for n in new do
      home := home.insert n name.toName
      own := own.push (n, name.toName)
  for (n, file) in own do
    unless visible.contains file do continue
    let some info := env.find? n | continue
    for used in mentioned info do
      -- Lean keeps lemmas such as `_simp_2` for whoever needs the same one next.
      if used.isInternalDetail then continue
      if let some source := home.find? used then
        unless ((visible.find? file).getD {}).contains source do
          throwError "{file} uses {used} of {source}, which it does not import"
  setEnv env
  for spec in strings stx[2][1] do
    let [file, name] := spec.splitOn ":" | throwError "expected FILE:THEOREM, not {spec}"
    let #[(root, _)] := own.filter fun (n, m) =>
      let n := (privateToUserName n).toString
      m == file.toName && (n == name || n.endsWith s!".{name}")
      | throwError "expected one theorem {spec}"
    for (m, first, last) in ← unusedBy env home own root do
      IO.println s!"unused {spec} {m} {first} {last}"

end
