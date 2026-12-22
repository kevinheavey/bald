import CoreLink
import Lean.Data.Json.Parser

/-! The part of YAML that `.tbd` files use: block mappings and sequences,
lists in brackets, plain and quoted scalars, and comments. Anything else is
an error. JSON is read into the same trees. -/
namespace MachoLink.Yaml
open CoreLink

inductive Node where
  | text (value : String)
  | list (items : List Node)
  | table (rows : List (String × Node))
  deriving Inhabited

/-- One line, or several that an open bracket joins. A dash that starts an
item becomes a line of its own, with the rest of its line indented more. -/
structure Line where
  indent : Nat
  dash : Bool
  data : ByteArray
  deriving Inhabited

def space (c : UInt8) : Bool := c == 32 || c == 9

def trimEnd (b : ByteArray) : ByteArray := Id.run do
  let mut n := b.size
  for _ in [:b.size] do
    if n > 0 && space (b.get! (n-1)) then n := n-1 else break
  return b.extract 0 n

def skipSpace (b : ByteArray) (p : Nat) : Nat := Id.run do
  let mut p := p
  for _ in [p:b.size] do
    if p < b.size && space (b.get! p) then p := p+1 else break
  return p

def ascii (b : ByteArray) (p : Nat) : Char := if p < b.size then Char.ofNat (b.get! p).toNat else '\x00'

/-- Split off leading dashes and add the line. -/
def addLine (lines : Array Line) (b : ByteArray) : Result (Array Line) := do
  let b := trimEnd b
  let mut lines := lines
  let mut p := skipSpace b 0
  require ((List.range p).all fun i => b.get! i == 32) "tab in indentation"
  for _ in [:b.size] do
    if ascii b p == '-' && (p+1 == b.size || ascii b (p+1) == ' ') then
      lines := lines.push ⟨p,true,.empty⟩
      p := skipSpace b (p+1)
    else break
  return if p < b.size then lines.push ⟨p,false,b.extract p b.size⟩ else lines

/-- The lines of a file, without comments. -/
def readLines (b : ByteArray) : Result (Array Line) := do
  let mut lines := #[]
  let mut line := ByteArray.empty
  let mut depth := 0
  let mut quote : Option Char := none
  let mut comment := false
  let mut skip := false
  for i in [:b.size] do
    let c := ascii b i
    if skip then
      skip := false
      line := line.push (b.get! i)
      continue
    if let some q := quote then
      require (c != '\n') "string continues on another line"
      line := line.push (b.get! i)
      if q == '\'' && c == q && ascii b (i+1) == q || q == '"' && c == '\\' then skip := true
      else if c == q then quote := none
      continue
    let fresh := line.isEmpty || " \t[,{".contains (ascii line (line.size-1))
    if c == '\n' then
      comment := false
      if depth == 0 then
        lines ← addLine lines line
        line := .empty
      else line := line.push 32
    else if comment || c == '\r' then continue
    else if c == '#' && fresh then comment := true
    else
      if (c == '\'' || c == '"') && fresh then quote := some c
      if c == '[' then depth := depth+1
      if c == ']' then
        require (depth > 0) "unmatched bracket"
        depth := depth-1
      line := line.push (b.get! i)
  require (depth == 0 && quote.isNone && !skip) "unfinished list or string"
  addLine lines line

/-- The bytes of a character that an escape names by its number. -/
def readEscape (b : ByteArray) (p digits : Nat) : Result ByteArray := do
  let mut n := 0
  for i in [:digits] do
    let c := ascii b (p+i)
    let some d := "0123456789abcdef".toList.idxOf? c.toLower | throw "invalid escape in string"
    n := 16*n+d
  require n.isValidChar "invalid character in string"
  return (String.singleton (Char.ofNat n)).toUTF8

/-- A quoted scalar that starts at `p`, and the position after it. -/
def readQuoted (b : ByteArray) (p : Nat) : Result (String × Nat) := do
  let q := b.get! p
  let mut p := p+1
  let mut out := ByteArray.empty
  for _ in [p:b.size] do
    if b.size ≤ p then break
    let c := b.get! p
    if c == q then
      if c == 39 && ascii b (p+1) == '\'' then
        out := out.push c
        p := p+2
      else return (spell out,p+1)
    else if c == 92 && q == 34 then
      let plain := fun (n : UInt8) => (ByteArray.empty.push n,2)
      let (more,length) ← match ascii b (p+1) with
        | '"' | '\\' | '/' | ' ' => pure (plain (b.get! (p+1)))
        | '0' => pure (plain 0)
        | 't' => pure (plain 9)
        | 'n' => pure (plain 10)
        | 'r' => pure (plain 13)
        | 'x' => pure (← readEscape b (p+2) 2,4)
        | 'u' => pure (← readEscape b (p+2) 4,6)
        | 'U' => pure (← readEscape b (p+2) 8,10)
        | _ => throw "unsupported escape in string"
      out := out++more
      p := p+length
    else
      out := out.push c
      p := p+1
  throw "unfinished string"

/-- A scalar or a list in brackets, and the position after it. A plain
scalar in a list ends at a comma or bracket. -/
def readValue (b : ByteArray) (p : Nat) (listed : Bool) : Nat → Result (Node × Nat)
  | 0 => throw "lists are nested too deeply"
  | depth+1 => do
    let c := ascii b p
    if c == '\'' || c == '"' then
      let (s,p) ← readQuoted b p
      return (.text s,p)
    if c == '[' then
      let mut items := []
      let mut p := skipSpace b (p+1)
      for _ in [:b.size] do
        if ascii b p == ']' then return (.list items.reverse,p+1)
        let (item,q) ← readValue b p true depth
        items := item :: items
        p := skipSpace b q
        if ascii b p == ',' then p := skipSpace b (p+1)
        else require (ascii b p == ']') "expected a comma in a list"
      throw "unfinished list"
    if "{}&*!|>%`,]".contains c then throw s!"unsupported YAML syntax at {spell (b.extract p (p+40))}"
    let mut last := p
    for i in [p:b.size] do
      if listed && (ascii b i == ',' || ascii b i == ']') then break
      last := i+1
    return (.text (spell (trimEnd (b.extract p last))),last)

def readWhole (b : ByteArray) (p : Nat) : Result Node := do
  let (value,last) ← readValue b p false 8
  require (skipSpace b last == b.size) "unexpected text after a value"
  return value

/-- The key that starts a line, and the position of its value. -/
def readKey (b : ByteArray) : Result (Option (String × Nat)) := do
  let ends := fun p => ascii b p == ':' && (p+1 == b.size || space (b.get! (p+1)))
  let c := ascii b 0
  if c == '[' then return none
  if c == '\'' || c == '"' then
    let (key,p) ← readQuoted b 0
    return if ends p then some (key,skipSpace b (p+1)) else none
  let some p := (List.range b.size).find? ends | return none
  return some (spell (trimEnd (b.extract 0 p)),skipSpace b (p+1))

/-- The node that starts on line `i`, and the line after it. -/
def readBlock (lines : Array Line) (i : Nat) : Nat → Result (Node × Nat)
  | 0 => throw "blocks are nested too deeply"
  | depth+1 => do
    let some first := lines[i]? | throw "missing value"
    let mut i := i
    if first.dash then
      let mut items := []
      for _ in [i:lines.size] do
        let some line := lines[i]? | break
        if !line.dash || line.indent != first.indent then break
        if lines[i+1]?.any (·.indent > first.indent) then
          let (item,next) ← readBlock lines (i+1) depth
          items := item :: items
          i := next
        else
          items := .text "" :: items
          i := i+1
      return (.list items.reverse,i)
    if (← readKey first.data).isNone then return (← readWhole first.data 0,i+1)
    let mut rows := []
    for _ in [i:lines.size] do
      let some line := lines[i]? | break
      if line.dash || line.indent != first.indent then break
      let some (key,p) ← readKey line.data | throw s!"expected a key at {spell (line.data.extract 0 40)}"
      require (rows.all (·.1 != key)) s!"repeated key {key}"
      if p < line.data.size then
        rows := (key,← readWhole line.data p) :: rows
        i := i+1
      else if lines[i+1]?.any fun l => l.indent > first.indent || l.dash && l.indent == first.indent then
        let (value,next) ← readBlock lines (i+1) depth
        rows := (key,value) :: rows
        i := next
      else
        rows := (key,.text "") :: rows
        i := i+1
    return (.table rows.reverse,i)

/-- Each document of a file, with what follows its `---`. -/
def readDocuments (b : ByteArray) : Result (List (String × Node)) := do
  let mut documents := []
  let mut tag : Option String := none
  let mut lines := #[]
  let finish := fun (documents : List (String × Node)) tag (lines : Array Line) => do
    if lines.isEmpty then
      require (tag == none) "empty document"
      return documents
    let (node,last) ← readBlock lines 0 16
    if let some line := lines[last]? then throw s!"unexpected indentation at {spell (line.data.extract 0 40)}"
    return (tag.getD "",node) :: documents
  for line in ← readLines b do
    let start := spell (line.data.extract 0 3)
    if line.indent == 0 && !line.dash && (start == "---" || start == "...") then
      documents ← finish documents tag lines
      lines := #[]
      tag := none
      if start == "---" then
        let p := skipSpace line.data 3
        tag := some (spell (line.data.extract p line.data.size))
    else lines := lines.push line
  return (← finish documents tag lines).reverse

/-- Strings become bytes here too. -/
def ofJson : Nat → Lean.Json → Result Node
  | 0, _ => throw "JSON is nested too deeply"
  | depth+1, j => do
    match j with
    | .null => return .text ""
    | .bool b => return .text (toString b)
    | .num n => return .text (toString n)
    | .str s => return .text (named s)
    | .arr xs => return .list (← xs.toList.mapM (ofJson depth))
    | .obj rows => return .table (← rows.toList.mapM fun (k,v) => do return (named k,← ofJson depth v))

def readJson (b : ByteArray) : Result Node := do
  let some s := String.fromUTF8? b | throw "JSON is not UTF-8"
  ofJson 16 (← Lean.Json.parse s)

namespace Node

def get? (key : String) : Node → Option Node
  | table rows => rows.lookup key
  | _ => none

def keys : Node → Result (List String)
  | table rows => return rows.map (·.1)
  | _ => throw "expected a mapping"

def string (what : String) : Node → Result String
  | text s => return s
  | _ => throw s!"{what} is not a string"

/-- A missing or empty value stands for an empty list. -/
def items (n : Node) (key : String) : Result (List Node) :=
  match n.get? key with
  | none | some (text "") => return []
  | some (list xs) => return xs
  | some _ => throw s!"{key} is not a list"

def strings (n : Node) (key : String) : Result (List String) := do (← n.items key).mapM (string key)

end Node

end MachoLink.Yaml
