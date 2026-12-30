import PeLinkExports

/-! Module definition files as LLD reads them. GNU ld has other rules (`Definition.parse`). Each character of the text is a byte.
What LLD takes and we do not: a second `NAME` or `LIBRARY`, after which it names the DLL and its import library differently,
and exports with the names that GNU ld gives to other statements. -/
namespace PeLink.Link
open CoreLink
namespace Definition

inductive Token where
  | word (text : String) (quoted : Bool)
  | equal
  /-- `==` -/
  | twice
  | comma
  deriving DecidableEq, Repr, Inhabited

/-- What LLD makes of a token where it takes any. -/
def Token.text : Token → String
  | .word s _ => s
  | .equal => "="
  | .twice => "=="
  | .comma => ","

def blank (c : Char) : Bool := [' ','\t','\r','\n','\x0b'].contains c

/-- What ends a word. A quotation mark and a form feed don't. -/
def stops (c : Char) : Bool := blank c || ['=',',',';'].contains c

/-- `fuel` is more than the length of the text. -/
def lex : Nat → List Char → Result (List Token)
  | 0, _ => .error "the file is too long"
  | _, [] => .ok []
  | fuel+1, c::cs =>
    if blank c || c == '\x0c' then lex fuel cs
    else if c == ';' then lex fuel (cs.dropWhile (· != '\n'))
    else if c == ',' then do return .comma :: (← lex fuel cs)
    else if c == '=' then match cs with
      | '='::cs => do return .twice :: (← lex fuel cs)
      | cs => do return .equal :: (← lex fuel cs)
    else if c == '"' then match cs.span (· != '"') with
      | (word,_::cs) => do return .word (String.ofList word) true :: (← lex fuel cs)
      | _ => .error "unterminated quotes"
    else do
      let (word,cs) := (c::cs).span (!stops ·)
      return .word (String.ofList word) false :: (← lex fuel cs)

/-- Words that begin a statement. LLD knows only EXPORTS, LIBRARY, NAME, STACKSIZE, HEAPSIZE and VERSION. -/
def statements : List String :=
  ["SECTIONS","SEGMENTS","EXPORTS","LIBRARY","NAME","STACKSIZE","HEAPSIZE","VERSION","IMPORTS","DESCRIPTION","CODE","DATA","STUB","EXETYPE",
   "EXCLUDE_SYMBOLS"]

/-- `DATA` says something about an export if it comes after `EXPORTS`. -/
def starts (inside : Bool) : Token → Bool
  | .word w false => statements.contains w && !(inside && w == "DATA")
  | _ => false

/-- Each statement with what belongs to it. `now` is the one that began last. -/
def cut (inside : Bool) (now : List Token) : List Token → List (List Token)
  | [] => [now]
  | t::ts => if starts inside t then now :: cut (t == .word "EXPORTS" false) [t] ts else cut inside (now ++ [t]) ts

/-- One export. -/
structure Entry where
  name : String
  /-- What it stands for, if that is not its own name. -/
  target : Option String := none
  ordinal : Option Nat := none
  nameless : Bool := false
  data : Bool := false
  constant : Bool := false
  hidden : Bool := false
  /-- After `==`: the name that only the import library gives. -/
  importName : Option String := none
  exportAs : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- Words that say something about the export before them. -/
def marks : List String := ["NONAME","DATA","PRIVATE","CONSTANT","EXPORTAS"]

/-- An ordinal has 16 bits. -/
def ordinalWord (w : String) : Option Nat := (inBase 10 w.toList).filter (· < 65536)

/-- NONAME counts only right after an ordinal. -/
def unnamed (e : Entry) : List Token → Entry × List Token
  | .word "NONAME" false :: ts => ({e with nameless := true},ts)
  | ts => (e,ts)

/-- What follows the name and the target. `fuel` is more than the number of tokens. -/
def described (e : Entry) : Nat → List Token → Result (Entry × List Token)
  | 0, _ => .error "the file is too long"
  | _, [] => .ok (e,[])
  | fuel+1, t::ts => match t with
    | .twice => match ts with
      | [] => .ok ({e with importName := none},[])
      | n::ts => described {e with importName := if n.text.isEmpty then none else some n.text} fuel ts
    | .equal | .comma => .error s!"unexpected {t.text} after export {e.name}"
    | .word w quoted =>
      if w == "EXPORTAS" && !quoted then match ts with
        | n::ts => .ok ({e with exportAs := some n.text},ts)
        | [] => .error "EXPORTAS without a name"
      else if w == "@" then match ts with
        | [] => .ok (e,[])
        | n::ts =>
          let number := match n with | .word n _ => ordinalWord n | _ => none
          let (e,ts) := unnamed {e with ordinal := number <|> e.ordinal} ts
          described e fuel ts
      else if w.startsWith "@" then match ordinalWord (w.drop 1).toString with
        | some n => let (e,ts) := unnamed {e with ordinal := some n} ts; described e fuel ts
        -- The next export. Functions with the calling convention `__fastcall` have such names.
        | none => .ok (e,t::ts)
      else if quoted then .ok (e,t::ts)
      else if w == "NONAME" then .error s!"NONAME without an ordinal for export {e.name}"
      else if w == "DATA" then described {e with data := true} fuel ts
      else if w == "PRIVATE" then described {e with hidden := true} fuel ts
      else if w == "CONSTANT" then described {e with constant := true} fuel ts
      else .ok (e,t::ts)

/-- Zero is no ordinal. -/
def Entry.check (e : Entry) : Result Entry := do
  let e := {e with ordinal := e.ordinal.filter (· != 0)}
  require (!e.nameless || e.ordinal.isSome) s!"export {e.name} has neither a name nor an ordinal"
  return e

def exportEntry : List Token → Result (Entry × List Token)
  | .word name quoted :: ts => do
    require (!name.isEmpty && (quoted || !marks.contains name)) s!"unexpected {name}"
    let (e,ts) ← match ts with
      | .equal :: .word target _ :: ts => do
        require (!target.isEmpty) s!"export {name} stands for nothing"
        pure ({name, target := some target},ts)
      | .equal :: _ => throw s!"export {name} stands for nothing"
      | ts => pure ({name},ts)
    let (e,ts) ← described e (ts.length+1) ts
    return (← e.check,ts)
  | t::_ => throw s!"unexpected {t.text}"
  | [] => throw "an export without a name"

/-- `fuel` is more than the number of tokens. -/
def entries : Nat → List Token → Result (List Entry)
  | 0, _ => .error "the file is too long"
  | _, [] => .ok []
  | fuel+1, ts => do
    let (e,ts) ← exportEntry ts
    return e :: (← entries fuel ts)

/-- What LLD takes from a definition file. -/
structure File where
  /-- `LIBRARY` or `NAME`, and what follows it. -/
  title : Option (Bool × String) := none
  entries : List Entry := []
  base : Option Nat := none
  stack : Option (Nat × Option Nat) := none
  heap : Option (Nat × Option Nat) := none
  version : Option (Nat × Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- Reserve, and perhaps commit. Without a commit size one that was given before stands. -/
def sizesOf (old : Option (Nat × Option Nat)) : List Token → Result (Option (Nat × Option Nat))
  | [.word a _] => do return some (← Link.number a,old.bind (·.2))
  | [.word a _,.comma,.word b _] => do return some (← Link.number a,some (← Link.number b))
  | _ => throw "invalid size"

/-- Nothing after the dot is zero. -/
def versionOf (v : String) : Result (Nat × Nat) :=
  let part := fun (s : String) => (inBase 10 s.toList).filter (· < 65536)
  match fields v '.' with
  | [a] => match part a with
    | some a => .ok (a,0)
    | none => .error s!"invalid version {v}"
  | [a,b] => match part a, if b.isEmpty then some 0 else part b with
    | some a, some b => .ok (a,b)
    | _, _ => .error s!"invalid version {v}"
  | _ => .error s!"invalid version {v}"

def File.titled (f : File) (library : Bool) : List Token → Result File
  | [] => .ok {f with title := some (library,"")}
  | .word n quoted :: ts => do
    require (quoted || !("BASE" :: marks).contains n) s!"unexpected {n}"
    let f := {f with title := some (library,n)}
    match ts with
    | [] => return f
    | [.word "BASE" false,.equal,.word b _] => return {f with base := some (← Link.number b)}
    | _ => throw s!"unexpected words after {n}"
  | _ => throw "invalid name"

def File.statement (f : File) : List Token → Result File
  | [] => .ok f
  | .word "EXPORTS" false :: ts => do return {f with entries := f.entries ++ (← Definition.entries (ts.length+1) ts)}
  | .word "HEAPSIZE" false :: ts => do return {f with heap := ← sizesOf f.heap ts}
  | .word "STACKSIZE" false :: ts => do return {f with stack := ← sizesOf f.stack ts}
  | [.word "VERSION" false,.word v _] => do return {f with version := some (← versionOf v)}
  | .word "LIBRARY" false :: ts => do require f.title.isNone "a second name"; f.titled true ts
  | .word "NAME" false :: ts => do require f.title.isNone "a second name"; f.titled false ts
  | t::_ => .error s!"unsupported statement {t.text}"

/-- LLD removes blanks from both ends, and Unicode's mark at the start. -/
def trimmed (text : List Char) : List Char :=
  let text := match text with
    | '\xef'::'\xbb'::'\xbf'::cs => cs
    | cs => cs
  (text.reverse.dropWhile fun c => blank c || c == '\x0c').reverse

def File.read (text : String) : Result File := do
  let cs := trimmed text.toList
  require (!cs.contains '\x00') "a zero byte"
  (cut false [] (← lex (cs.length+1) cs)).foldlM File.statement {}

/-! ### What the linker does with it -/

/-- The linker does not support other names in import libraries. -/
def Entry.offered (e : Entry) : Result Offered := do
  require (e.importName.isNone && e.exportAs.isNone) s!"unsupported other name for export {e.name}"
  return {Offered.of e.name e.target with
    ordinal := e.ordinal, nameless := e.nameless, hidden := e.hidden, kind := if e.constant then .const else if e.data then .data else .code}

def File.definition (f : File) : Result Definition := do
  let title := f.title.filter (·.2 != "")
  return {
    name := title.map fun (library,n) => if n.contains '.' then n else n ++ if library then ".dll" else ".exe"
    library := f.title.any (·.1), exports := (← f.entries.mapM Entry.offered).toArray
    base := f.base, stack := f.stack, heap := f.heap, version := f.version}

/-- The definition file with these bytes, for GNU ld with `bfd`. -/
def load (data : ByteArray) (bfd : Bool) : Result Definition :=
  if bfd then match String.fromUTF8? data with
    | some text => parse text
    | none => .error "not UTF-8"
  else do (← File.read (spell data)).definition

end Definition
end PeLink.Link
