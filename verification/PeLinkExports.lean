import PeLinkView
import CoreLinkCommand
import PeLinkMerging

/-! What a DLL is asked to offer: `/export` options and directives, and
module definition files. -/
namespace PeLink.Link
open CoreLink

/-! ### Numbers -/

def digitOf (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat-48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat-87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat-55) else none

def inBase (b : Nat) (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
    cs.foldlM (fun n c => (digitOf c).bind fun d => if d < b then some (n*b+d) else none) 0

/-- As in C, with a prefix for hexadecimal and octal numbers. -/
def number (s : String) : Result Nat :=
  let read := match s.toList with
    | '0'::'x'::cs | '0'::'X'::cs => inBase 16 cs
    | '0'::c::cs => inBase 8 (c::cs)
    | cs => inBase 10 cs
  match read with
  | some n => .ok n
  | none => .error s!"invalid number {s}"

/-- The parts of a word between a character. -/
def fields (s : String) (c : Char) : List String := (s.toList.splitOn c).map String.ofList

/-- An ordinal, once it is read. -/
def ordinalOf (s : String) (n : Nat) : Result Nat := if 0 < n && n < 65536 then .ok n else .error s!"invalid ordinal {s}"

/-- One request to export something. -/
structure Offered where
  /-- What importers call it. -/
  name : String
  /-- The symbol that it stands for. -/
  symbol : String
  /-- The symbol that stands for it in the objects of importers. -/
  link : String := name
  /-- The export of another DLL that it stands for instead, as `DLL.NAME`. -/
  forward : Option String := none
  ordinal : Option Nat := none
  /-- Importers find it by its ordinal alone. -/
  nameless : Bool := false
  kind : ImportKind := .code
  /-- Not in the import library. -/
  hidden : Bool := false
  /-- Only an object asks for it. -/
  directive : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Offered

def wish (e : Offered) : Wish := ⟨e.name,e.forward.getD e.symbol,e.forward.isSome,e.ordinal,e.nameless,
  (if e.kind == .data then ["data"] else []) ++ (if e.kind == .const then ["constant"] else []) ++ if e.hidden then ["private"] else [],e.directive⟩

/-- `NAME` or `NAME=SYMBOL`, where a symbol with a dot names another DLL. -/
def of (name : String) (symbol : Option String) : Offered :=
  match symbol with
  | none => { name, symbol := name }
  | some s => if s != name && s.contains '.' then { name, symbol := "", forward := some s } else { name, symbol := s }

/-- On i386, requests spell a name as C does and symbols have an underscore in front,
unless the name shows that it is complete. Directives of MSVC's compilers name symbols. The name that a
DLL shows has no underscore, except that MSVC's linkers leave one in `_f@8`. -/
def decorate (e : Offered) (m : Machine) (gnu directive : Bool) : Offered :=
  if m != .i386 then e else
    let full := fun (s : String) =>
      if directive && !gnu || s.startsWith "@" || s.startsWith "?" || (s.splitOn "@@").length > 1 || !gnu && s.contains '@' then s else "_" ++ s
    let link := full e.name
    { e with link, symbol := if e.forward.isSome then "" else full e.symbol
             name := if link.startsWith "_" && (gnu || !link.contains '@') then (link.drop 1).toString else link }

/-- Drop the size of the arguments, and the `@` in front of a `__fastcall` function. -/
def killAt (name : String) : String :=
  if name.startsWith "?" then name else
    let name := if name.startsWith "@" then (name.drop 1).toString else name
    (name.splitOn "@").headD name

/-- `read` is how the number is written. Nothing reads one after NONAME. -/
def number (e : Offered) (read : String → Result Nat) (s : String) : Result Offered := do
  require (!e.nameless) s!"an ordinal after NONAME for export {e.name}"
  return { e with ordinal := some (← ordinalOf s (← read s)) }

/-- A word after the name. None if it is not one of these. -/
def word (e : Offered) (s : String) : Option Offered :=
  match s.toLower with
  | "noname" => some { e with nameless := true }
  | "data" => some { e with kind := .data }
  | "constant" => some { e with kind := .const }
  | "private" => some { e with hidden := true }
  | _ => none

/-- Only GNU ld makes up a number for an export without a name. -/
def numbered (e : Offered) : Result Unit := require (!e.nameless || e.ordinal.isSome) s!"export {e.name} has neither a name nor an ordinal"

def check (e : Offered) : Result Offered := do
  require (!e.name.isEmpty && (e.forward.isSome || !e.symbol.isEmpty)) "an export without a name"
  return e

/-- The value of `/export`: `NAME[=SYMBOL][,@ORDINAL[,NONAME]][,DATA][,PRIVATE]`. -/
def parse (s : String) : Result Offered := do
  let first::rest := s.splitOn "," | throw "an export without a name"
  let e ← match first.splitOn "=" with
    | [name] => pure (of name none)
    | [name,symbol] => pure (of name (some symbol))
    | _ => throw s!"invalid export {s}"
  let e ← rest.foldlM (init := e) fun e w =>
    if w.startsWith "@" then e.number Link.number (w.drop 1).toString else
      match e.word w with
      | some e => .ok e
      | none => .error s!"unsupported export {s}"
  e.check

end Offered

/-- Objects are read more than once, so what they ask for counts once. -/
def addExport (all : Array Offered) (e : Offered) : Array Offered := if e.directive && all.contains e then all else all.push e

/-- GNU ld can't read a forwarder to a number. -/
def gnuTarget (target : String) : Result Unit := require (!target.contains '#') s!"unsupported export of {target}"

/-- GNU ld can't read a number in a directive, and leaves it out with all that follows. -/
def gnuDirective (value : String) : Result String := do
  let first::rest := value.splitOn "," | return value
  gnuTarget first
  return ",".intercalate (first :: rest.takeWhile fun w => !w.startsWith "@")

/-- One request for each name. The targets of the others have to be defined too. `whole` gives the symbol that a name leads to, which on i386
can have the size of the arguments. -/
def mergeExports (bfd : Bool) (whole : String → String) (all : Array Offered) : Result (Merged Offered) := do
  let view := fun (e : Offered) => let w := e.wish; {w with target := if w.forward then w.target else whole w.target}
  if bfd then return mergeGnu view (fun e r => {e with ordinal := r.ordinal, nameless := r.nameless}) all.toList
  for e in all do e.numbered
  if let some n := repeated view all.toList then throw s!"two exports have one ordinal, {n}"
  return mergeWindows view ({· with directive := false}) all.toList

/-- Give each export without an ordinal one after all that were asked for,
in the order of the names, and put them in order of ordinal. -/
def numberExports (all : Array Offered) : Result (Array Offered) := do
  let highest := all.foldl (fun n e => max n (e.ordinal.getD 0)) 0
  let (fixed,free) := all.toList.partition (·.ordinal.isSome)
  let free := (free.mergeSort fun a b => decide (a.name ≤ b.name)).mapIdx fun i e => { e with ordinal := some (highest+1+i) }
  let sorted := (fixed ++ free).mergeSort fun a b => decide (a.ordinal.getD 0 ≤ b.ordinal.getD 0)
  for (a,b) in sorted.zip (sorted.drop 1) do
    require (a.ordinal != b.ordinal) s!"exports {a.name} and {b.name} have one ordinal"
  require (sorted.all (·.ordinal.getD 0 < 65536)) "too many exports"
  return sorted.toArray

/-! ### Module definition files -/

/-- What a definition file says. -/
structure Definition where
  /-- The name of the module, with its extension. -/
  name : Option String := none
  /-- It says LIBRARY. -/
  library : Bool := false
  exports : Array Offered := #[]
  base : Option Nat := none
  /-- Reserve, and perhaps commit. -/
  stack : Option (Nat × Option Nat) := none
  heap : Option (Nat × Option Nat) := none
  version : Option (Nat × Nat) := none
  deriving Repr, Inhabited

namespace Definition

private def finish (word : List Char) (done : List String) : List String :=
  if word.isEmpty then done else String.ofList word.reverse :: done

/-- Words, `=`, `==` and `,`, last first. A quoted word starts with a
quotation mark, so that it is not taken for a keyword. -/
private def scan (word : List Char) (done : List String) : List Char → Result (List String)
  | [] => .ok (finish word done)
  | ';'::cs => comment (finish word done) cs
  | '"'::cs => quoted ['"'] (finish word done) cs
  | '='::'='::cs => scan [] ("==" :: finish word done) cs
  | '='::cs => scan [] ("=" :: finish word done) cs
  | ','::cs => scan [] ("," :: finish word done) cs
  | c::cs => if Command.unixSpace c || c == '\x00' then scan [] (finish word done) cs else scan (c::word) done cs
where
  comment (done : List String) : List Char → Result (List String)
    | [] => .ok done
    | '\n'::cs => scan [] done cs
    | _::cs => comment done cs
  quoted (word : List Char) (done : List String) : List Char → Result (List String)
    | [] => .error "unterminated quotes"
    | '"'::cs => scan [] (String.ofList word.reverse :: done) cs
    | c::cs => quoted (c::word) done cs

private def keywords : List String :=
  ["NAME","LIBRARY","EXPORTS","HEAPSIZE","STACKSIZE","VERSION","SECTIONS","SEGMENTS","IMPORTS","DESCRIPTION","STUB","CODE","DATA"]

private def bare (s : String) : String := if s.startsWith "\"" then (s.drop 1).toString else s

/-- Whether a word can be a name. -/
private def isWord (s : String) : Bool := !["=","==",","].contains s

/-- As in C, but for the prefix `0X`, which GNU ld does not read. -/
def number (s : String) : Result Nat :=
  let digits := fun (b : Nat) (cs : List Char) => cs.foldlM (init := 0) fun n c =>
    let d := if c.isDigit then c.toNat-48 else if 'a' ≤ c && c ≤ 'f' then c.toNat-87 else if 'A' ≤ c && c ≤ 'F' then c.toNat-55 else b
    if d < b then some (n*b+d) else none
  let read := match s.toList with
    | '0'::'x'::c::cs => digits 16 (c::cs)
    | '0'::c::cs => digits 8 (c::cs)
    | [] => none
    | cs => digits 10 cs
  match read with
  | some n => .ok n
  | none => .error s!"invalid number {s}"

def decimal (s : String) : Result Nat := match s.toNat? with
  | some n => .ok n
  | none => .error s!"invalid number {s}"

/-- GNU ld reads ordinals as in C, too, but LLD doesn't. -/
def ordinals (bfd : Bool) : String → Result Nat := if bfd then number else decimal

/-- The words after an export's name. An `@` that no number follows begins the next name. -/
private def attributes (bfd : Bool) (e : Offered) : Nat → List String → Result (Offered × List String)
  | 0, ws => .ok (e,ws)
  | fuel+1, ws =>
    match ws with
    | "@"::n::ws => do attributes bfd (← e.number (ordinals bfd) n) fuel ws
    | "=="::_ => .error s!"unsupported other name for export {e.name}"
    | w::rest =>
      if w.startsWith "@" && ((w.drop 1).toString.toList.head?.any Char.isDigit) then do attributes bfd (← e.number (ordinals bfd) (w.drop 1).toString) fuel rest
      else match e.word w with
        | some e => attributes bfd e fuel rest
        | none => .ok (e,ws)
    | [] => .ok (e,[])

private def offers (bfd : Bool) (d : Definition) : Nat → List String → Result (Definition × List String)
  | 0, ws => .ok (d,ws)
  | fuel+1, ws =>
    match ws with
    | [] => .ok (d,[])
    | name::rest =>
      if keywords.contains name then .ok (d,ws)
      else if !isWord name then .error s!"unexpected {name}"
      else do
        let (symbol,rest) ← match rest with
          | "="::s::rest => if isWord s then pure (some (named (bare s)),rest) else throw s!"unexpected {s}"
          | "="::[] => throw s!"export {name} stands for nothing"
          | _ => pure (none,rest)
        let (e,rest) ← attributes bfd (.of (named (bare name)) symbol) (rest.length+1) rest
        offers bfd { d with exports := addExport d.exports (← e.check) } fuel rest

private def sizes : List String → Result ((Nat × Option Nat) × List String)
  | a::","::b::ws => do return ((← number a,some (← number b)),ws)
  | a::ws => do return ((← number a,none),ws)
  | [] => .error "missing size"

private def statements (bfd : Bool) (d : Definition) : Nat → List String → Result Definition
  | 0, _ => .error "the file is too long"
  | fuel+1, ws =>
    match ws with
    | [] => .ok d
    | "EXPORTS"::ws => do
      let (d,ws) ← offers bfd d (ws.length+1) ws
      statements bfd d fuel ws
    | "HEAPSIZE"::ws => do
      let (n,ws) ← sizes ws
      statements bfd { d with heap := some n } fuel ws
    | "STACKSIZE"::ws => do
      let (n,ws) ← sizes ws
      statements bfd { d with stack := some n } fuel ws
    | "VERSION"::v::ws => do
      let version ← match v.splitOn "." with
        | [a] => do pure (← decimal a,0)
        | [a,b] => do pure (← decimal a,← decimal b)
        | _ => throw s!"invalid version {v}"
      statements bfd { d with version := some version } fuel ws
    | kind::ws =>
      if kind != "LIBRARY" && kind != "NAME" then .error s!"unsupported statement {kind}" else do
        if ws.head? == some "BASE" then throw s!"{kind} needs a name before BASE"
        let d := {d with library := kind == "LIBRARY"}
        let (d,ws) := match ws with
          | name::rest =>
            if !isWord name || keywords.contains name then (d,ws) else
              let name := named (bare name)
              ({ d with name := some (if name.contains '.' then name else name ++ if kind == "NAME" then ".exe" else ".dll") },rest)
          | [] => (d,ws)
        match ws with
        | "BASE"::"="::n::ws => do statements bfd { d with base := some (← number n) } fuel ws
        | ws => statements bfd d fuel ws

/-- `bfd` as GNU ld reads it, and not LLD. -/
def parse (text : String) (bfd : Bool := false) : Result Definition := do
  let words := (← scan [] [] text.toList).reverse
  statements bfd {} (words.length+1) words

end Definition
end PeLink.Link
