import SystemLinkCompareDebugFields
import SystemLinkCompareDebugSymbols

/-! Check a link map: every row says what the finished file has, and no section or
name of the inputs is missing. GNU ld and LLD have different formats. -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish

namespace Map

inductive Line where
  | output (name : String) (addr size : Nat)
  | input (name file : String) (addr size : Nat)
  /-- LLD also gives the size. -/
  | symbol (name : String) (addr : Nat) (size : Option Nat)
  deriving BEq, Hashable

def hexadecimal? (s : String) : Option Nat :=
  if s.isEmpty then none else s.toList.foldlM (init := 0) fun n c =>
    let d := "0123456789abcdef".toList.idxOf c
    if d < 16 then some (16*n+d) else none

/-- With `0x` in front. -/
def prefixed? (s : String) : Option Nat := if s.startsWith "0x" then hexadecimal? (s.drop 2).toString else none

def words (s : String) : List String := (s.splitOn " ").filter (!·.isEmpty)

/-- The words of a row. A section name in front of two numbers can have spaces. -/
def joined (s : String) : List String :=
  let ws := words s
  match (List.range ws.length).find? fun i => i > 1 && (prefixed? (ws.getD i "")).isSome && (prefixed? (ws.getD (i+1) "")).isSome with
  | some i => ((s.splitOn (" "++ws.getD i "")).headD "").trimAscii.toString :: ws.drop i
  | none => ws

def bad (line : String) : Check α := wrong "map" s!"unexpected line: {line}"

/-- Split off a name that starts at this column. Names can have spaces, so take all
of the text in front of the last words. -/
private def field (s : String) (n : Nat) : String := ((s.drop n).toString.trimAsciiEnd).toString

/-- What GNU ld writes about its script. Bald has none of it. -/
def script (s : String) : Bool :=
  let ws := words s
  [" *","LOAD ","OUTPUT(","/DISCARD/","START GROUP","END GROUP"].any (fun p : String => s.startsWith p) || s.endsWith "(size before relaxing)" ||
    ws.head? == some "[!provide]" || ws.any (["=","PROVIDE","ASSERT","FILL","*fill*"].contains ·) || s.startsWith " *fill*" ||
    ws.length == 1 && !s.startsWith " " || s.contains '(' && s.startsWith " " && !s.contains "0x"

/-- The rows of the format of GNU ld. -/
def gnu (text : String) (strict : Bool) : Check (List Line) := do
  let lines := text.splitOn "\n"
  let some at_ := lines.idxOf? "Linker script and memory map" | wrong "map" "missing title"
  let mut out := []
  -- A long name has its numbers on the next line.
  let mut open_ : Option String := none
  for line in lines.drop (at_+1) do
    if !strict && line.endsWith "(size before relaxing)" then continue
    if line.isEmpty then
      if open_.isSome && strict then bad (open_.getD "")
      open_ := none
      continue
    let whole := match open_ with
      | some name => if line.startsWith "                0x" then name ++ line else line
      | none => line
    let continued := open_.isSome && line.startsWith "                0x"
    if open_.isSome && !continued && strict then bad (open_.getD "")
    open_ := none
    let ws := joined whole
    if whole.startsWith "                " then
      if let a::_::_ := ws then
        if let some n := prefixed? a then
          -- A name of C++ or Rust can have spaces.
          let rest := ((whole.trimAsciiStart.toString.drop a.length).toString.trimAscii).toString
          if !strict then if let name::_::_ := rest.splitOn " = " then
            let name := if name.startsWith "PROVIDE" then ((name.splitOn "(").getLastD "").trimAscii.toString else name
            if name != "." then out := .symbol name n none::out
            continue
          out := .symbol rest n none::out
          continue
      if strict || !script whole then bad whole
      continue
    if (ws.length == 1 || strict && !whole.contains "0x") && !whole.contains '(' then
      open_ := some whole
      continue
    if whole.startsWith " " then
      match ws with
      | name::a::n::file =>
        if let (some a,some n,_::_) := (prefixed? a,prefixed? n,file) then
          out := .input name (String.intercalate " " file) a n::out
          continue
      | _ => pure ()
    else match ws with
      | [name,a,n] =>
        if let (some a,some n) := (prefixed? a,prefixed? n) then
          out := .output name a n::out
          continue
      | _ => pure ()
    if strict || !script whole then bad whole
  if open_.isSome && strict then bad (open_.getD "")
  return out.reverse

/-- The table that LLD writes. -/
def lld (text : String) : Check (List Line) := do
  let title::lines := text.splitOn "\n" | wrong "map" "missing title"
  must (words title == ["VMA","LMA","Size","Align","Out","In","Symbol"]) "map" "unexpected title"
  let mut out := []
  for line in lines do
    if line.isEmpty then continue
    let a::l::n::align::_ := words line | bad line
    let (some a,some l,some n,some _) := (hexadecimal? a,hexadecimal? l,hexadecimal? n,align.toNat?) | bad line
    must (a == l) "map" s!"different load address: {line}"
    let rest := field line 49
    if rest.startsWith "                " then out := .symbol (field rest 16) a (some n)::out
    else if rest.startsWith "        " then
      let place := field rest 8
      let parts := place.splitOn ":("
      if place.contains '=' && parts.length == 1 then continue
      let name := parts.getLastD ""
      must (parts.length ≥ 2 && name.endsWith ")") "map" s!"unexpected line: {line}"
      out := .input (name.dropEnd 1).toString (String.intercalate ":(" parts.dropLast) a n::out
    else
      if rest.isEmpty then bad line
      if !rest.contains '=' then out := .output rest a n::out
  return out.reverse

end Map

/-- The rows of a map that agree with the file. -/
structure Mapped where
  outputs : Nat := 0
  inputs : Nat := 0
  symbols : Nat := 0

/-- Whether a linker can write this name in another way. -/
def sourced (n : String) : Bool := n.startsWith "_Z" || n.startsWith "_R"

/-- Sections in the map and nowhere else, and the other way round. -/
private def silent (n : Name) : Bool := [".symtab",".strtab",".shstrtab"].any (n == ascii ·)

def Context.mapped (c : Context) (sheet : Sheet c) (at_ : Std.HashMap Key Nat) (bytes : ByteArray) (strict : Bool) : Check Mapped := do
  let part := "map"
  let some s := String.fromUTF8? bytes | wrong part "not text"
  let table := (Map.words ((s.splitOn "\n").headD "")).head? == some "VMA"
  let lines ← if table then Map.lld s else Map.gnu s strict
  -- What has to be there: sections with a place, and their names.
  let mut wanted : Std.HashMap (String × String × Nat) (Nat × List Key) := {}
  let mut due : Std.HashSet Key := {}
  let mut files : Std.HashSet String := {}
  for h : i in [:c.units.size] do
    let u := c.units[i]
    files := files.insert u.name
    for (s,j) in u.object.sections.toList.zipIdx do
      if s.size == 0 then continue
      let place := match at_[(i,j)]? with
        | some a => some a
        | none => match sheet.own.spots[(i,j)]? with
          | some (.whole _ a) => some a
          | _ => none
      let some a := place | continue
      let key := (u.name,text s.name,a)
      wanted := wanted.insert key (s.size,(i,j)::((wanted.getD key (0,[])).2))
      due := due.insert (i,j)
  let mut names : Std.HashMap String (List Nat) := {}
  let note := fun (m : Std.HashMap String (List Nat)) (n : Name) a => m.insert (text n) (a::m.getD (text n) [])
  for s in c.symbols do
    -- LLD gives positions in thread-local storage.
    if table && s.kind == 6 then names := note names s.name s.value
    if s.sect != 0 || s.value != 0 then
      let tls := if s.kind == 6 then c.file.tlsBase else 0
      names := note names s.name (s.value+tls)
      -- A copied variable without the version of its library.
      if s.name.data.contains 64 then names := note names (bare s.name) (s.value+tls)
  let mut globals : Std.HashMap Key (List (Name × Nat)) := {}
  for h : i in [:c.units.size] do
    for s in c.units[i].object.symbols do
      if s.sect == 0 || s.sect ≥ 0x100000000 || s.kind == 3 || s.name.isEmpty then continue
      let k := (i,s.sect-1)
      let some a := at_[k]? | continue
      names := note names s.name (a+s.value)
      if !s.isLocal then globals := globals.insert k ((s.name,a+s.value)::globals.getD k [])
  let encoded : Std.HashSet Nat := names.fold (init := {}) fun out n vs => if sourced n then out.insertMany vs else out
  let mut rows := (c.file.rows.toList.drop 1).filter fun r => !silent r.name && r.name != ascii ".gnu_debuglink"
  let mut out : Mapped := {}
  let mut current : Option (Nat × Nat) := none
  let mut seen : Std.HashSet Map.Line := {}
  let mut found : List (Key × List (String × Nat)) := []
  for line in lines do
    match line with
    | .output name a n =>
      if table && silent (ascii name) then current := none; continue
      match rows with
      | r::rest =>
        if text r.name == name then
          rows := rest
          -- The size of compressed sections is that of their contents.
          let full := (sheet.own.index[r.name]?).bind fun o => (sheet.data[o]?).map ByteArray.size
          must (r.addr == a && (r.size == n || full == some n)) part s!"{name} is not at {a} with {n} bytes"
          current := some (a,if r.allocated then n else max n (full.getD n))
          out := {out with outputs := out.outputs+1}
          continue
      | [] => pure ()
      -- GNU ld lists sections of its script that stay empty.
      must (!strict && n == 0) part s!"{name} is not the next section of the file"
      current := some (a,0)
    | .input name file a n =>
      if n == 0 && !strict then continue
      let some (start,size) := current | if table then continue else wrong part s!"{name} is in no section"
      must (start ≤ a && (a+n ≤ start+size || a ≤ start+size)) part s!"{name} of {file} is outside its section"
      found := match wanted[(file,name,a)]? with
        | some (_,k::_) => (k,[])::found
        | _ => found
      match wanted[(file,name,a)]? with
      | some (size,k::ks) =>
        must (size == n) part s!"{name} of {file} has another size"
        wanted := wanted.insert (file,name,a) (size,ks)
        due := due.erase k
      | _ =>
        -- Merged strings, unwinding records and storage that linkers make.
        let base := (name.splitOn "+0x").headD ""
        let merged := c.units.any fun u => u.name == file && u.object.sections.any fun s =>
          text s.name == base && (!s.allocated || !solid s || s.size == 0)
        -- A section without names of its own, such as the end of `.init`.
        let nameless := c.units.any fun u => u.name == file && u.object.sections.any fun s =>
          text s.name == base && s.size == n && solid s && decide (c.file.Has s a)
        must (merged || nameless || file == "<internal>" || ["COMMON"].contains name && files.contains file ||
          !strict && files.contains file && !(c.units.any fun u => u.name == file && u.object.sections.any (text ·.name == name))) part
          s!"{name} of {file} is not at {a}"
      out := {out with inputs := out.inputs+1}
    | .symbol name a _ =>
      if current.isNone && table then continue
      -- GNU ld also lists names of shared libraries, with an address in those.
      if !strict && name.contains '@' then continue
      -- Two constructors can have one name in the source.
      must (!strict || encoded.contains a || !seen.contains line) part s!"{name} is listed twice"
      seen := seen.insert line
      match names[name]? with
      | some values => must (values.contains a) part s!"{name} is not at {a}"
      | none =>
        -- Linkers write C++ and Rust names as in the source. Compare only the place.
        let coded := encoded.contains a
        must (coded || c.symbols.isEmpty && !(files.contains name)) part s!"{name} is not a name of the program"
      found := match found with
        | (k,ns)::rest => (k,(name,a)::ns)::rest
        | [] => []
      out := {out with symbols := out.symbols+1}
  if let r::_ := rows then wrong part s!"missing {text r.name}"
  -- One of several folded sections stands for all of them.
  let crowds := c.crowds at_
  let absent := due.toList.filter fun k => ((at_[k]?).bind (crowds[·]?)).all fun ks => ks.all due.contains
  if let k::_ := absent then wrong part s!"missing {c.label k}"
  for (k,ns) in found do
    for (n,a) in globals.getD k [] do
      if temporary n || (c.owners[n]?).any (·.1 != k.1) then continue
      must (ns.contains (text n,a) || table || sourced (text n) && ns.any (·.2 == a)) part s!"missing {text n}"
  return out

end SystemLink.Debug
