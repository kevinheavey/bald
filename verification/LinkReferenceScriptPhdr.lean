import DynRegionImage
import LinkReferenceScriptSymbols

/-! Keep PHDRS declarations beside the static script. The ordinary
interpreter still determines the order and addresses of all live inputs.
The explicit declaration count fixes SIZEOF_HEADERS before selection. -/
namespace LinkReference.ScriptPhdr
open LinkObjects Relr.Dynamic Relr.Elf

def stackKind := 0x6474e551
def indexKind := 0x6474e550
def propertyKind := 0x6474e553
def noteKind (k : Nat) := k == 4 || k == propertyKind

def auxiliaryKind (k : Nat) := k == 7 || k == indexKind

structure Draft where
  decls : List Region.Decl
  suffixes : List Script.Words

structure Spec where
  decls : List Region.Decl
  named : List (String × Script.Words)
  anchors : List (String × Script.Section) := []
  extra : Bool := false

def carry (s : Spec) (prev : List String) (name : String) :=
  let next := (s.named.lookup name).getD []
  if next.isEmpty then prev else next

def size (ds : List Region.Decl) := Headers.reserve false ds.length

/-- Each output belongs to one LOAD. A script can add table, stack,
note, TLS and unwind declarations. A named LOAD may contain many consecutive outputs. -/
def supported (ds : List Region.Decl) (i : Nat) (d : Region.Decl) :=
  (d.addr.isNone || d.kind == 1) && d.name != "NONE" && d.name.toList.all Script.ident &&
  if d.kind == 1 then
    [4,5,6].contains d.flags && d.fileHdr == d.table &&
      (!d.fileHdr || !(ds.take i).any (·.kind == 1))
  else if d.kind == 6 then
    d.flags == 4 && d.table && !d.fileHdr && i == 0 && ds.any (·.fileHdr)
  else if d.kind == 4 then d.flags == 4 && !d.fileHdr && !d.table
  else if auxiliaryKind d.kind || d.kind == propertyKind then
    d.flags == 4 && !d.fileHdr && !d.table && !(ds.take i).any (·.kind == d.kind)
  else d.kind == stackKind && d.flags == 6 && !d.table && !d.fileHdr && i+1 == ds.length

def valid (ds : List Region.Decl) :=
  56*ds.length ≤ 65536 && (ds.map (·.name)).eraseDups.length == ds.length &&
    ds.any (·.kind == 1) && ds.indexed.all fun (i,d) => supported ds i d

/-- Only a colon immediately after a body or its bank can introduce a
tag. A colon in an address, selector or conditional stays in the script. -/
def untag : Nat → Script.Words → Option (Script.Words × List Script.Words)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | k+1,t::ts => do
    if t != "{" then
      let (rest,labels) ← untag k ts
      return (t::rest,labels)
    let p ← Script.splitOn ts "}"
    let (bank,tail) := Region.suffixBank p.right
    let (load,tail) := Script.loadSuffix tail
    let (tags,tail) := Region.tags tail
    let (rest,labels) ← untag k tail
    let suffix := (bank.map fun n => [">",n]).getD [] ++ (load.map fun n => ["AT",">",n]).getD []
    return ("{" :: (p.left ++ ["}"] ++ suffix ++ rest),tags::labels)

/-- Some RV64 producers append a target attributes header even for
explicit PHDRS. The audit checks the full row and its file extent. -/
def hasAttributes (ds : List Region.Decl) (b : ByteArray) :=
  number b 18 2 == 243 && number b 56 2 == ds.length+1

def tableSize (ds : List Region.Decl) (candidate : Option ByteArray) :=
  size ds + if candidate.any (hasAttributes ds) then 56 else 0

/-- Demand a representable flag word before calling the ELF parser,
which otherwise truncates its numeric argument to the field width. -/
def normalize : Script.Words → Option Script.Words
  | [] => some []
  | "AT"::"("::arg::")"::ts => do
    let n ← Script.literal false arg
    return "AT"::"("::toString n::")"::(← normalize ts)
  | "FLAGS"::"("::arg::")"::ts => do
    let n ← Script.literal false arg
    guard (n < 2^32)
    return "FLAGS"::"("::toString n::")"::(← normalize ts)
  | t::ts => do
    let kind := match t with
      | "PT_GNU_STACK" => toString stackKind
      | "PT_GNU_EH_FRAME" => toString indexKind
      | "PT_TLS" => "7"
      | "PT_NOTE" => "4"
      | "PT_GNU_PROPERTY" => toString propertyKind
      | x => match Script.literal false x with
        | some k => if noteKind k then toString k else x
        | none => x
    let rest ← normalize ts
    if (kind == "4" || kind == toString propertyKind) && ts.head? == some ";" then
      return kind::"FLAGS"::"("::"4"::")"::rest
    return kind::rest

def parse (candidate : Option ByteArray) (ts : Script.Words) : Option (String × Draft) := do
  let prefixTokens ← Script.splitOn ts "PHDRS"
  let "{"::tail := prefixTokens.right | none
  -- Reuse the checked region parser, which also accepts numeric kinds.
  let block ← Script.splitOn tail "}"
  let decls ← normalize block.left
  let (ds,[]) ← Region.declarations (decls.length+1) (decls ++ ["}"]) | none
  guard (valid ds)
  let pre ← Script.splitOn (prefixTokens.left ++ block.right) "SECTIONS"
  let "{"::body := pre.right | none
  let (body,suffixes) ← untag (body.length+1) body
  let words := pre.left ++ ["SECTIONS","{"] ++ body
  let words := words.map fun t => if t == "SIZEOF_HEADERS" then toString (tableSize ds candidate) else t
  return (String.intercalate " " words,⟨ds,suffixes⟩)

def extract (script : Option String) (candidate : Option ByteArray) : ResultOf (Option String × Option Draft) := do
  let some src := script | return (none,none)
  if !src.contains "PHDRS" then return (script,none)
  let some ts := Script.layoutTokens src | throw "invalid script"
  if !((ts.takeWhile (· != "SECTIONS")).contains "PHDRS") then return (script,none)
  let some (src,draft) := parse candidate ts | throw "unsupported PHDRS declarations"
  return (some src,some draft)

/-- Collect names after conditional assignments have been resolved.
Keep suffixes indexed by output name across orphan insertion. -/
def describe (draft : Draft) (opt : LinkOptions) (runtime : Bool := false) : ResultOf Spec := do
  need (runtime || !draft.decls.any fun d => auxiliaryKind d.kind)
    "runtime program headers require TLS or unwind input"
  let some cs := opt.script.bind Script.script | throw "missing PHDRS script"
  let names := (cs.filter (·.assignment.isNone)).map (·.name)
  need (names.length == draft.suffixes.length && names.eraseDups.length == names.length)
    "ambiguous PHDRS outputs"
  for tags in draft.suffixes do
    let namesOf := fun k => tags.filter fun n => draft.decls.any fun d => d.kind == k && d.name == n
    let note := (namesOf 4).length
    let prop := (namesOf propertyKind).length
    let runtimeTags := (namesOf 7).length + (namesOf indexKind).length
    need (tags.isEmpty || ((namesOf 1).length == 1 && tags.eraseDups.length == tags.length &&
      note ≤ 1 && prop ≤ note && runtimeTags + note ≤ 1 && tags.length == 1 + runtimeTags + note + prop))
      "invalid output segment name"
  return {decls := draft.decls, named := names.zip draft.suffixes}

end LinkReference.ScriptPhdr
