import Lean

/-! Count the lines that a reader has to understand to know what a statement says: every definition
that it reaches through types and through the bodies of definitions. Theorems count with what they
say only if a type mentions them, and never with their proofs. Lean's own modules are left out,
and so are comments and blank lines.

    lean --run ../scripts/claim-size.lean MODULE NAME...

Run it in verification/ with LEAN_PATH set. It prints the lines of each module, then the sum.
Several names count together, each line once. With --not NAME before them, it leaves out what
NAME reaches too, which gives the lines that are new. -/
open Lean

/-- Lean's own packages, which come with the toolchain. -/
def own (m : Name) : Bool := [`Init,`Std,`Lean,`Lake].contains m.getRoot

partial def reach (env : Environment) (roots : List Name) : NameSet := go {} roots where
  go (seen : NameSet) : List Name → NameSet
    | [] => seen
    | n::rest =>
      if seen.contains n then go seen rest else
      let foreign := (env.getModuleIdxFor? n).any fun i => own env.header.moduleNames[i.toNat]!
      if foreign then go seen rest else
      let next := match env.find? n with
        | none => []
        | some (.thmInfo _) => []
        | some (.inductInfo x) => x.type.getUsedConstants.toList ++ x.ctors
        | some (.defnInfo x) => x.type.getUsedConstants.toList ++ x.value.getUsedConstants.toList
        | some (.opaqueInfo x) => x.type.getUsedConstants.toList ++ x.value.getUsedConstants.toList
        | some c => c.type.getUsedConstants.toList
      match env.find? n with
      | some (.thmInfo _) => go seen rest
      | _ => go (seen.insert n) (next ++ rest)

/-- Which lines hold more than comments, starting from line 1. -/
def solid (text : String) : Array Bool := Id.run do
  let mut depth := 0
  let mut out := #[]
  for line in text.splitOn "\n" do
    let mut cs := line.toList
    let mut some_ := false
    while !cs.isEmpty do
      match cs with
      | '/'::'-'::rest => depth := depth+1; cs := rest
      | '-'::'/'::rest => depth := depth-1; cs := rest
      | '-'::'-'::rest => cs := if depth == 0 then [] else rest
      | c::rest =>
        if depth == 0 && !c.isWhitespace then some_ := true
        cs := rest
      | [] => pure ()
    out := out.push some_
  return out

/-- The place in the source of a declaration, or of the one that Lean made it for. -/
partial def range (env : Environment) (n : Name) : Option DeclarationRange :=
  match declRangeExt.find? (level := .server) env n with
  | some r => some r.range
  | none => match n with
    | .str p _ | .num p _ => range env p
    | .anonymous => none

def lines (env : Environment) (names : NameSet) : NameMap (Std.HashSet Nat) := Id.run do
  let mut out := {}
  for n in names do
    let some i := env.getModuleIdxFor? n | continue
    let some r := range env n | continue
    let m := env.header.moduleNames[i.toNat]!
    let old := (out.find? m).getD {}
    out := out.insert m ((List.range (r.endPos.line+1-r.pos.line)).foldl (fun s k => s.insert (r.pos.line+k)) old)
  return out

def main (args : List String) : IO UInt32 := do
  let some first := args[0]? | IO.eprintln "usage: claim-size.lean MODULE [--not NAME]... NAME..."; return 2
  let rec split : List String → List Name × List Name
    | "--not"::x::rest => let (a,b) := split rest; (x.toName::a,b)
    | x::rest => let (a,b) := split rest; (a,x.toName::b)
    | [] => ([],[])
  let (known,roots) := split (args.drop 1)
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := first.toName}] {} (trustLevel := 1024) (loadExts := false)
  for n in known ++ roots do
    if (env.find? n).isNone then IO.eprintln s!"unknown name {n}"; return 2
  let old := lines env (reach env known)
  let mut sum := 0
  let mut rows := #[]
  for (m,found) in lines env (reach env roots) do
    let path := System.FilePath.mk (m.toString ++ ".lean")
    if !(← path.pathExists) then continue
    let good := solid (← IO.FS.readFile path)
    let before := (old.find? m).getD {}
    let n := (found.toList.filter fun k => good.getD (k-1) false && !before.contains k).length
    sum := sum+n
    if n != 0 then rows := rows.push (n,m)
  for (n,m) in rows.qsort fun a b => a.1 > b.1 do IO.println s!"{n}\t{m}"
  IO.println s!"{sum}\ttotal"
  return 0
