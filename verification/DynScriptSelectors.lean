import DynScriptOrder

/-! Read the file and section parts of one input description together.
A list of patterns has a single stable input order. -/
namespace Relr.Dynamic.Script

def closing (acc : Nat × Option Nat) (t : Nat × String) : Nat × Option Nat :=
  if acc.2.isSome then acc
  else if t.2 == ")" then (acc.1 - 1,if acc.1 == 0 then some t.1 else none)
  else if t.2 == "(" then (acc.1+1,none) else acc

def argument (ts : Words) : Option Slice := do
  let i ← (ts.indexed.foldl closing (0,none)).2
  cut ts i

def exclusions (ts : Words) : Option (List FilePattern × Words) := do
  let "EXCLUDE_FILE"::"("::rest := ts | return ([],ts)
  let p ← argument rest
  let files ← (p.left.filter (· != ",")).mapM filePattern
  guard (!files.isEmpty)
  return (files,p.right)

def clauses : Nat → Nat → Words → Option (List Pattern × List (Nat × List FilePattern))
  | _,_,[] => some ([],[])
  | 0,_,_ => none
  | k+1,i,","::ts => clauses k i ts
  | k+1,i,ts => do
    let (excluded,n::tail) ← exclusions ts | none
    guard (!["(",")",",","EXCLUDE_FILE"].contains n)
    let p ← pattern n
    let (ps,es) ← clauses k (i+1) tail
    return (p::ps,if excluded.isEmpty then es else (i,excluded)::es)

def selector (file : String) (exclude : List FilePattern) : Nat → Words → Option Selector
  | 0,_ => none
  | k+1,ts => do
    if let fn::"("::rest := ts then
      if fn != "EXCLUDE_FILE" then
        let s ← selector file exclude k (← inner rest)
        let keys ← match fn with
          | "SORT" | "SORT_BY_NAME" => some [SortKey.name]
          | "SORT_BY_ALIGNMENT" => some [.alignment]
          | "SORT_BY_INIT_PRIORITY" => some [.priority]
          | "REVERSE" => some [.reverse]
          | "SORT_NONE" => some []
          | _ => none
        return {s with keys := keys ++ s.keys}
    let (ps,localExclusions) ← clauses (ts.length+1) 0 ts
    guard (!ps.isEmpty)
    if file == "*" && exclude.isEmpty && localExclusions.isEmpty then return {patterns := ps}
    let f := {file := ← filePattern file, exclude, localExclusions : FileFilter}
    return {patterns := ps,scope := some (.files f #[])}

def inputSpec (ts : Words) : Option (Selector × Words) := do
  let (excluded,file::"("::body) ← exclusions ts | none
  guard (!["KEEP","FILL","EXCLUDE_FILE","SORT","SORT_BY_NAME","SORT_BY_ALIGNMENT",
    "SORT_BY_INIT_PRIORITY","REVERSE","SORT_NONE"].contains file)
  let p ← argument body
  return (← selector file excluded (p.left.length+1) p.left,p.right)

end Relr.Dynamic.Script
