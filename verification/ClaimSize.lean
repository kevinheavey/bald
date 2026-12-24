import Lean

/-! How much a reader has to understand to know what a definition says: every definition of this repository that it
reaches, without proofs. `lean --run ClaimSize.lean MODULE NAME... [--list]` prints the lines with code and with comments, by module.
Several definitions count together, each line once. -/
open Lean

/-- The declaration whose source has this one. Structures and matches make others, which have no place of their own. -/
partial def written (env : Environment) (n : Name) : Option (Name × DeclarationRange) :=
  match declRangeExt.find? env n with
  | some r => some (n,r.range)
  | none => if n.isAnonymous then none else written env n.getPrefix

/-- What the reader has to look at next. A proof counts neither itself nor what it uses. -/
def uses (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ match c with
    | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo d => d.ctors.toArray
    | _ => #[]

def reach (env : Environment) (start : List Name) : IO (Std.HashSet Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := start
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    let some c := env.find? n | continue
    -- Proofs, and everything that Lean's own library has.
    if c matches .thmInfo _ then continue
    let some i := env.getModuleIdxFor? n | continue
    unless ← System.FilePath.pathExists s!"{env.header.moduleNames[i.toNat]!}.lean" do continue
    seen := seen.insert n
    for m in uses c do todo := m :: todo
  return seen

unsafe def main (args : List String) : IO UInt32 := do
  let (options,wanted) := args.partition (·.startsWith "--")
  let module :: starts@(_::_) := wanted | IO.eprintln "usage: ClaimSize MODULE NAME... [--list]"; return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := module.toName}] {} (loadExts := true)
  for name in starts do unless env.contains name.toName do IO.eprintln s!"no definition {name}"; return 2
  let mut lines : Std.HashMap Name (Std.HashSet Nat) := {}
  let mut names : Std.HashSet Name := {}
  for n in ← reach env (starts.map (·.toName)) do
    let some i := env.getModuleIdxFor? n | continue
    let some (owner,r) := written env n | continue
    names := names.insert owner
    lines := lines.alter env.header.moduleNames[i.toNat]! fun s =>
      some ((List.range (r.endPos.line+1-r.pos.line)).foldl (fun s k => s.insert (r.pos.line+k)) (s.getD {}))
  let mut total := (0,0)
  for (m,ls) in lines.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    let source ← IO.FS.lines s!"{m}.lean"
    let mut code := 0
    let mut comments := 0
    let mut inside := false
    for i in [:source.size] do
      let text := source[i]!.trimAscii.toString
      let opens := text.startsWith "/-"
      let comment := inside || opens || text.startsWith "--"
      if (inside || opens) && text.endsWith "-/" then inside := false else if opens then inside := true
      if ls.contains (i+1) && !text.isEmpty then
        if comment then comments := comments+1 else code := code+1
    IO.println s!"{m}: {code} lines of code, {comments} of comments"
    total := (total.1+code,total.2+comments)
  if options.contains "--list" then
    for n in names.toArray.qsort (·.toString < ·.toString) do IO.println s!"  {n}"
  IO.println s!"{", ".intercalate starts} reaches {total.1} lines of code and {total.2} of comments in {names.size} definitions"
  return 0
