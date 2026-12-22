import DynScriptGlob
import DynScriptParse

/-! Preserve wildcard word boundaries in selectors. Outside a selector,
operators still have their normal expression meaning. -/
namespace Relr.Dynamic.Script

def quoted (s : String) : Bool := s.startsWith "\"" && s.endsWith "\"" && s.length ≥ 2

def unquote (s : String) :=
  if quoted s then ((s.drop 1).dropEnd 1).toString else s

/-- A single name, a common prefix, or a general wildcard. -/
inductive Pattern where
  | exact (name : String)
  | starts (stem : String)
  | glob (atoms : List Glob.Atom)
  deriving Repr

/-- Linker-created contributions are addressed by private exact
selectors. Even a catch-all rule in the source must leave them alone. -/
def privateTag := "\x01ld."

def Pattern.test (name : String) : Pattern → Bool
  | .exact n => name == n
  | .starts n => !name.startsWith privateTag && name.startsWith n
  | .glob as => !name.startsWith privateTag && Glob.accept as name.toList

private def letter : List Char → Option (Char × List Char)
  | '\\'::c::cs => some (c,cs)
  | '\\'::_ | [] => none
  | c::cs => some (c,cs)

private def ranges : Nat → Bool → List Char → Option (List (Char × Char) × List Char)
  | 0,_,_ => none
  | _+1,false,']'::cs => some ([],cs)
  | k+1,_,cs => do
    let (lo,tail) ← letter cs
    let (hi,tail) ← match tail with
      | '-'::']'::_ => some (lo,tail)
      | '-'::rest => letter rest
      | _ => some (lo,tail)
    guard (lo ≤ hi)
    let (more,rest) ← ranges k false tail
    return ((lo,hi)::more,rest)

def atoms : Nat → List Char → Option (List Glob.Atom)
  | _,[] => some []
  | 0,_ => none
  | k+1,'*'::cs => do return .star::(← atoms k cs)
  | k+1,'?'::cs => do return .one::(← atoms k cs)
  | k+1,'['::cs => do
    let neg := cs.head? == some '!' || cs.head? == some '^'
    let (rs,tail) ← ranges (cs.length+1) true (if neg then cs.tail else cs)
    return .group neg rs::(← atoms k tail)
  | k+1,cs => do
    let (c,tail) ← letter cs
    return .literal c::(← atoms k tail)

def pattern (token : String) : Option Pattern := do
  let n := unquote token
  guard (!n.isEmpty && !n.contains '\x00')
  let plain := fun (s : String) => !s.toList.any (fun c => ['*','?','[','\\'].contains c)
  if plain n then return .exact n
  if n.endsWith "*" && plain (n.dropEnd 1).toString then return .starts (n.dropEnd 1).toString
  return .glob (← atoms (n.length+1) n.toList)

/-- Keep lexeme boundaries until the selector context is known.
Whitespace and comments both separate adjacent section patterns. -/
def chunks (ps : List Piece) : Array Words := Id.run do
  let mut out := #[]
  let mut pending := []
  for (keep,cs) in ps do
    let s := String.ofList cs
    if !keep || ["{","}","(",")",";",","].contains s then
      unless pending.isEmpty do out := out.push pending.reverse
      pending := []
      if keep then out := out.push [s]
    else pending := s::pending
  unless pending.isEmpty do out := out.push pending.reverse
  return out

/-- A contiguous output name such as .note.ABI-tag may contain a
hyphen. Preserve that name in a declaration or a section query,
even through another tokenization pass. Keep ordinary subtraction. -/
private def dashed (part : Words) : Option Words := do
  let dots := part.takeWhile (· != ":")
  let some first := dots.head? | none
  guard (first.startsWith "." && first.length > 1 && dots.contains "-")
  let name := String.join dots
  guard (name.toList.all fun c => ident c || c == '-')
  return ("\"" ++ name ++ "\"") :: part.drop dots.length

def layoutTokens (src : String) : Option Words := do
  let ps ← lex src.length src.toList
  let mut out : Array String := #[]
  let mut braces := 0
  let mut depth := 0
  let mut assignment := false
  let mut expressionCall := false
  for part in chunks ps do
    match part with
    | ["/","DISCARD","/"] => out := out.push "/DISCARD/"; continue
    | ["{"] => braces := braces+1; assignment := false
    | ["}"] => braces := braces-1; assignment := false
    | [";"] => assignment := false
    | ["("] =>
      if depth == 0 then
        expressionCall := out.back?.any fun s =>
          ["ASSERT","PROVIDE","PROVIDE_HIDDEN","HIDDEN","FILL","BYTE","SHORT","LONG","QUAD","SQUAD"].contains s
      depth := depth+1
    | [")"] => depth := depth-1
    | _ =>
      if depth == 0 && part.any assignmentToken then
        assignment := true
      let query := out.back? == some "(" && out[out.size-2]?.any fun fn =>
        ["ADDR","LOADADDR","SIZEOF","ALIGNOF"].contains fn
      if (braces == 1 && depth == 0 && !assignment) || query then
        if let some name := dashed part then
          out := out ++ name.toArray
          continue
      if braces ≥ 2 && !assignment && !(depth > 0 && expressionCall) then
        out := out.push (String.join part)
        continue
    out := out ++ part.toArray
  return out.toList

end Relr.Dynamic.Script
