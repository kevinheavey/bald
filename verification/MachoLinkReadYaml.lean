import CoreLink
import Lean.Data.Json.Parser

/-! The part of YAML that `.tbd` files use: block mappings and sequences,
lists in brackets, plain and quoted scalars, and comments. Anything else is
an error. Each reader returns what follows what it read. JSON is read into the same trees. -/
namespace MachoLink.Yaml
open CoreLink

inductive Node where
  | text (value : String)
  | list (items : List Node)
  | table (rows : List (String × Node))
  deriving Inhabited

abbrev Bytes := List UInt8

def spelled (b : Bytes) : String := spell ⟨b.toArray⟩

def space (c : UInt8) : Bool := c == 32 || c == 9

/-- Past the spaces on a line, and a comment after them. -/
def gap (b : Bytes) : Bytes :=
  match b with
  | c::cs => if space c then (match cs.dropWhile space with | 35::r => r.dropWhile (· != 10) | r => r) else b
  | [] => []

/-- Past everything that separates the items of a list. A comment needs a space before it, which `fresh` stands for. -/
def blank : (fresh comment : Bool) → Bytes → Bytes
  | _, _, [] => []
  | fresh, true, c::cs => if c == 10 then blank true false cs else blank fresh true cs
  | fresh, false, c::cs =>
    if space c || c == 10 then blank true false cs
    else if c == 35 && fresh then blank fresh true cs
    else c::cs

/-- What follows a line that ends here. -/
def ends (b : Bytes) : Option Bytes :=
  match gap b with
  | [] => some []
  | 10::r => some r
  | _ => none

/-- A quoted string up to its last quote, which stays on its line, and what follows. -/
def quoted (q : UInt8) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | [c] => if c == q then some ([],[]) else none
  | c::d::cs =>
    if c == q then (if q == 39 && d == q then (quoted q cs).map fun (s,r) => (c::s,r) else some ([],d::cs))
    else if c == 10 then none
    else if c == 92 && q == 34 then (quoted q cs).map fun (s,r) => (c::d::s,r)
    else (quoted q (d::cs)).map fun (s,r) => (c::s,r)

/-- The bytes of a character that an escape names by its number. -/
def readEscape (digits : Bytes) : Result Bytes := do
  let some ds := digits.mapM fun c => "0123456789abcdef".toList.idxOf? (Char.ofNat c.toNat).toLower | throw "invalid escape in string"
  let n := ds.foldl (16*·+·) 0
  require n.isValidChar "invalid character in string"
  return (String.singleton (Char.ofNat n)).toUTF8.data.toList

/-- Replace the escapes between double quotes. `fuel` is the length. -/
def unescape : Nat → Bytes → Result Bytes
  | _, [] => .ok []
  | 0, _ => throw "unfinished string"
  | fuel+1, 92::d::cs => do
    let digits := fun n => do
      require (n ≤ cs.length) "invalid escape in string"
      return (← readEscape (cs.take n))++(← unescape fuel (cs.drop n))
    match Char.ofNat d.toNat with
    | '"' | '\\' | '/' | ' ' => return d::(← unescape fuel cs)
    | '0' => return 0::(← unescape fuel cs)
    | 't' => return 9::(← unescape fuel cs)
    | 'n' => return 10::(← unescape fuel cs)
    | 'r' => return 13::(← unescape fuel cs)
    | 'x' => digits 2
    | 'u' => digits 4
    | 'U' => digits 8
    | _ => throw "unsupported escape in string"
  | fuel+1, c::cs => return c::(← unescape fuel cs)

/-- A quoted scalar, after its first quote. -/
def readQuoted (q : UInt8) (b : Bytes) : Result (Bytes × Bytes) := do
  let some (s,r) := quoted q b | throw "unfinished string"
  return (← if q == 34 then unescape s.length s else pure s,r)

/-- A scalar without quotes, backwards, and what follows. In a list it ends at a comma or bracket. -/
def plain (listed : Bool) : (fresh : Bool) → (word : Bytes) → Bytes → Bytes × Bytes
  | _, word, [] => (word,[])
  | fresh, word, c::cs =>
    if c == 10 || listed && (c == 44 || c == 93) then (word,c::cs)
    else if c == 35 && fresh then (word,cs.dropWhile (· != 10))
    else plain listed (space c) (c::word) cs

/-- The items of a list after its first bracket, and what follows its last one. -/
def readItems (value : Bytes → Result (Node × Bytes)) : Nat → (fresh : Bool) → List Node → Bytes → Result (Node × Bytes)
  | 0, _, _, _ => throw "unfinished list"
  | fuel+1, fresh, items, b =>
    match blank fresh false b with
    | 93::r => .ok (.list items.reverse,r)
    | b => do
      let (item,r) ← value b
      match blank false false r with
      | 44::r => readItems value fuel false (item::items) r
      | 93::r => return (.list (item::items).reverse,r)
      | _ => throw "expected a comma in a list"

/-- A scalar or a list in brackets, and what follows it. No list has more than `size` items. -/
def readValue (size : Nat) : (depth : Nat) → (listed : Bool) → Bytes → Result (Node × Bytes)
  | 0, _, _ => throw "lists are nested too deeply"
  | _, _, [] => throw "missing value"
  | depth+1, listed, c::cs => do
    if c == 39 || c == 34 then
      let (s,r) ← readQuoted c cs
      return (.text (spelled s),r)
    if c == 91 then return ← readItems (readValue size depth true) size false [] cs
    if "{}&*!|>%`,]#@\n".toList.contains (Char.ofNat c.toNat) then throw s!"unsupported YAML syntax at {spelled ((c::cs).take 40)}"
    let (word,r) := plain listed false [c] cs
    return (.text (spelled (word.dropWhile space).reverse),r)

/-- A key without quotes, backwards, and what follows its colon. -/
def plainKey : Bytes → Bytes → Option (Bytes × Bytes)
  | _, [] => none
  | word, c::cs =>
    if c == 58 && cs.head?.all (fun d => space d || d == 10) then some (word,cs)
    else if c == 10 then none
    else plainKey (c::word) cs

/-- The key that a line starts with, and what follows its colon. -/
def readKey : Bytes → Result (Option (String × Bytes))
  | [] => return none
  | c::cs => do
    if c == 91 then return none
    if c == 39 || c == 34 then
      let (s,r) ← readQuoted c cs
      match r with
      | 58::r => return if r.head?.all fun d => space d || d == 10 then some (spelled s,r) else none
      | _ => return none
    return (plainKey [] (c::cs)).map fun (word,r) => (spelled (word.dropWhile space).reverse,r)

/-- What a line says, or several that belong to one list. A dash that starts an item is apart from what follows it. -/
inductive Line where
  | dash (indent : Nat)
  | row (indent : Nat) (key : String) (value : Option Node)
  | item (indent : Nat) (value : Node)
  deriving Inhabited

def Line.indent : Line → Nat
  | dash n | row n .. | item n _ => n

/-- A value that nothing follows on its line, and the next line. -/
def readWhole (size : Nat) (b : Bytes) : Result (Node × Bytes) := do
  let (value,r) ← readValue size 8 false b
  let some r := ends r | throw s!"unexpected text after a value: {spelled (r.take 40)}"
  return (value,r)

def Line.isDash : Line → Bool
  | dash _ => true
  | _ => false

/-- What follows the dashes of a line, and the next line. -/
def readContent (size indent : Nat) (b : Bytes) : Result (Line × Bytes) := do
  match ← readKey b with
  | none => do
    let (value,r) ← readWhole size b
    return (.item indent value,r)
  | some (key,r) =>
    match ends r with
    | some r => return (.row indent key none,r)
    | none => do
      let (value,r) ← readWhole size (r.dropWhile space)
      return (.row indent key (some value),r)

/-- How many spaces there are, added to `n`. -/
def indentation : Nat → Bytes → Nat × Bytes
  | n, 32::b => indentation (n+1) b
  | n, b => (n,b)

/-- Split off the dashes that a line starts with, and read the rest. The result is backwards. -/
def readLine (size : Nat) : (fuel : Nat) → (indent : Nat) → List Line → Bytes → Result (List Line × Bytes)
  | 0, _, _, _ => throw "too many dashes"
  | fuel+1, n, lines, b => do
    let found := match b with
      | 45::cs => if cs.head?.all fun d => d == 32 || d == 10 then some cs else none
      | _ => none
    match found with
    | some cs => match ends cs with
      | some r => return (.dash n::lines,r)
      | none =>
        let (m,cs) := indentation (n+1) cs
        readLine size fuel m (.dash n::lines) cs
    | none => do
      let (line,r) ← readContent size n b
      return (line::lines,r)

/-- Whether a line that starts here separates documents. -/
def separates : Bytes → Bool
  | a::b::c::_ => a == b && b == c && (a == 45 || a == 46)
  | _ => false

/-- The lines of a document, and what follows it. -/
def readLines (size : Nat) : (fuel : Nat) → List Line → Bytes → Result (List Line × Bytes)
  | _, lines, [] => .ok (lines.reverse,[])
  | 0, _, _ => throw "too many lines"
  | fuel+1, lines, b => do
    let (n,r) := indentation 0 b
    -- A comment can start here too.
    match ends (32::r) with
    | some r => readLines size fuel lines r
    | none =>
      if separates b then return (lines.reverse,b)
      require (r.head? != some 9) "tab in indentation"
      let (lines,r) ← readLine size 16 n lines r
      readLines size fuel lines r

mutual
/-- The node that starts with the first line, and the lines after it. -/
def readBlock : (fuel : Nat) → List Line → Result (Node × List Line)
  | 0, _ => throw "blocks are nested too deeply"
  | _, [] => throw "missing value"
  | _+1, .item _ value::lines => .ok (value,lines)
  | fuel+1, .dash n::lines => readList fuel n [] (.dash n::lines)
  | fuel+1, .row n key value::lines => readTable fuel n [] (.row n key value::lines)

/-- The items whose dashes have `n` spaces before them. -/
def readList : (fuel n : Nat) → List Node → List Line → Result (Node × List Line)
  | 0, _, _, _ => throw "blocks are nested too deeply"
  | fuel+1, n, items, .dash m::lines =>
    if m != n then .ok (.list items.reverse,.dash m::lines)
    else if lines.head?.any (·.indent > n) then do
      let (item,lines) ← readBlock fuel lines
      readList fuel n (item::items) lines
    else readList fuel n (.text ""::items) lines
  | _, _, items, lines => .ok (.list items.reverse,lines)

/-- The keys with `n` spaces before them. -/
def readTable : (fuel n : Nat) → List (String × Node) → List Line → Result (Node × List Line)
  | 0, _, _, _ => throw "blocks are nested too deeply"
  | fuel+1, n, rows, .row m key value::lines =>
    if m != n then .ok (.table rows.reverse,.row m key value::lines)
    else if rows.any (·.1 == key) then throw s!"repeated key {key}"
    else match value with
      | some value => readTable fuel n ((key,value)::rows) lines
      | none =>
        if lines.head?.any (fun l => l.indent > n || l.isDash && l.indent == n) then do
          let (value,lines) ← readBlock fuel lines
          readTable fuel n ((key,value)::rows) lines
        else readTable fuel n ((key,.text "")::rows) lines
  | _, _, rows, lines => .ok (.table rows.reverse,lines)
end

/-- Each document of a file, with what follows its `---`. -/
def readDocuments_ (size : Nat) : (fuel : Nat) → (tag : Option String) → List (String × Node) → Bytes → Result (List (String × Node))
  | 0, _, _, _ => throw "too many documents"
  | fuel+1, tag, documents, b => do
    let (lines,r) ← readLines size size [] b
    let documents ← if lines.isEmpty then do
        require (tag == none) "empty document"
        pure documents
      else do
        let (node,left) ← readBlock (6*lines.length+7) lines
        require left.isEmpty "unexpected indentation"
        pure ((tag.getD "",node)::documents)
    match r with
    | 45::_::_::r =>
      let tag := (r.takeWhile (· != 10)).dropWhile space
      readDocuments_ size fuel (some (spelled (tag.reverse.dropWhile space).reverse)) documents ((r.dropWhile (· != 10)).drop 1)
    | _::_::_::r =>
      let some r := ends r | throw "unexpected text after a document"
      readDocuments_ size fuel none documents r
    | _ => return documents.reverse

/-- A line can end with two bytes. -/
def dropReturns : Bytes → Bytes
  | 13::10::cs => 10::dropReturns cs
  | c::cs => c::dropReturns cs
  | [] => []

def readDocuments (b : ByteArray) : Result (List (String × Node)) := do
  let b := b.data.toList
  let b := if b.contains 13 then dropReturns b else b
  require (!b.contains 13) "carriage return inside a line"
  readDocuments_ (b.length+1) (b.length+1) none [] b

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
