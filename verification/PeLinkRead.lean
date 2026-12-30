import PeLinkInput

/-! Read one COFF object, ordinary or bigobj, or one short import record.

Rows of the file's symbol table are numbered with their auxiliary records.
`ObjectFile` counts only symbols, so every reference is renumbered here and
one to an auxiliary record is an error. Import library members in the older
form are ordinary objects made of `.idata$` sections. -/
namespace PeLink
open CoreLink

/-- A name that ends at a zero byte or fills its field. -/
def shortName (b : ByteArray) (p width : Nat) : Result String := do
  let raw ← slice b p width
  return spell (raw.extract 0 (findZero raw 0 width))

def machineOf : Nat → Result Machine
  | 0x14c => .ok .i386
  | 0x8664 => .ok .x64
  | 0xaa64 => .ok .arm64
  | m => .error s!"unsupported machine {m}"

structure Header where
  machine : Option Machine
  sections : Nat
  /-- File position of the first section header. -/
  first : Nat
  /-- File position of the symbol table, or zero. -/
  table : Nat
  /-- Symbol table rows, including auxiliary records. -/
  rows : Nat
  /-- Bytes in a row. -/
  width : Nat

def bigClass : List UInt8 :=
  [0xc7,0xa1,0xba,0xd1,0xee,0xba,0xa9,0x4b,0xaf,0x20,0xfa,0xf6,0x6a,0xa4,0xdc,0xb8]

/-- Whether the file starts with the words 0 and 0xffff, which no ordinary
object does. -/
def anonymous (b : ByteArray) : Bool := (b.extract 0 4).toList == [0,0,0xff,0xff]

def isBig (b : ByteArray) : Bool := anonymous b && (b.extract 12 28).toList == bigClass

def header (b : ByteArray) : Result Header := do
  let big := isBig b
  let word ← field b (if big then 6 else 0) 2
  let machine ← if word == 0 then pure none else some <$> machineOf word
  let h ← if big then do
      require ((← field b 4 2) == 2) "unsupported bigobj version"
      pure ⟨machine, ← field b 44 4, 56, ← field b 48 4, ← field b 52 4, 20⟩
    else
      pure ⟨machine, ← field b 2 2, 20+(← field b 16 2), ← field b 8 4, ← field b 12 4, 18⟩
  require (h.first+40*h.sections ≤ b.size) "truncated section headers"
  require (h.rows == 0 || h.first+40*h.sections ≤ h.table) "symbol table overlaps the headers"
  require (h.table+h.rows*h.width ≤ b.size) "truncated symbol table"
  return h

/-- A name in the string table, which follows the symbol table and starts
with its own size. -/
def longName (b : ByteArray) (h : Header) (offset : Nat) : Result String := do
  require (h.table != 0) "long name without a string table"
  let start := h.table+h.rows*h.width
  let stop := start+(← field b start 4)
  require (stop ≤ b.size) "truncated string table"
  let p := start+offset
  require (4 ≤ offset && p < stop) s!"string offset {offset} out of range"
  let last := findZero b p stop
  require (last < stop) "unterminated string"
  return spell (b.extract p last)

def digit64 (c : Char) : Option Nat :=
  if c.isUpper then some (c.toNat-65)
  else if c.isLower then some (c.toNat-71)
  else if c.isDigit then some (c.toNat+4)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

/-- The string offset that a section name spells as `/decimal` or `//base64`. -/
def nameOffset (digits : List Char) : Option Nat :=
  match digits with
  | [] => none
  | '/' :: [] => none
  | '/' :: ds => ds.foldlM (fun n c => (64*n+·) <$> digit64 c) 0
  | ds => ds.foldlM (fun n c => if c.isDigit then some (10*n+c.toNat-48) else none) 0

def sectionName (b : ByteArray) (h : Header) (p : Nat) : Result String := do
  let name ← shortName b p 8
  match name.toList with
  | '/' :: digits =>
    match nameOffset digits with
    | some offset => longName b h offset
    | none => .error s!"bad section name {name}"
  | _ => return name

def hasFlag (flags mask : Nat) : Bool := flags &&& mask != 0

/-- IMAGE_SCN_TYPE_NO_PAD is the old spelling of one-byte alignment. -/
def alignment (flags : Nat) : Result (Option Nat) := do
  let code := flags/2^20 % 16
  require (code < 15) "unknown section alignment"
  return if hasFlag flags 8 then some 1 else if code == 0 then none else some (2^(code-1))

def withoutAlign (flags : Nat) : Nat := flags - flags/2^20 % 16 * 2^20

/-- Add the relocation record at `p`, still naming a symbol table row. An x64
PAIR record holds a number for the span-dependent one before it. -/
def addFixup (b : ByteArray) (machine : Option Machine) (done : Array Fixup) (p : Nat) :
    Result (Array Fixup) := do
  let target ← field b (p+4) 4
  let kind ← field b (p+8) 2
  if machine == some .x64 && kind == 15 then
    match done.back? with
    | some f =>
      require (f.kind == 14) "PAIR relocation without its partner"
      return done.pop.push { f with addend := signed 4 target }
    | none => .error "PAIR relocation without its partner"
  else return done.push { offset := ← field b p 4, kind, target }

/-- Position and number of a section's relocation records. A section with
more than 65534 keeps the number in an extra first record. -/
def relocations (b : ByteArray) (p flags : Nat) : Result (Nat × Nat) := do
  let start ← field b (p+24) 4
  let count ← field b (p+32) 2
  if hasFlag flags 0x1000000 then
    require (count == 0xffff && start != 0) "bad extended relocation count"
    let all ← field b start 4
    require (0xffff < all) "bad extended relocation count"
    return (start+10,all-1)
  else return (start,count)

/-- Section `i` as its header describes it. Fixups name symbol table rows,
and `comdat` is left for the symbol table to fill in. -/
def sectionAt (b : ByteArray) (h : Header) (i : Nat) : Result Section := do
  let p := h.first+40*i
  let name ← sectionName b h p
  label s!"section {i+1} {name}" do
    let flags ← field b (p+36) 4
    require ((← field b (p+12) 4) == 0) "nonzero address"
    let raw ← field b (p+16) 4
    let start ← field b (p+20) 4
    let zero := hasFlag flags 0x80
    let data ← if zero || start == 0 then pure .empty else slice b start raw
    let extent ← field b (p+8) 4
    let size := if zero then max raw extent else raw
    let (first,count) ← relocations b p flags
    require (count == 0 || (first != 0 && first+10*count ≤ b.size)) "truncated relocations"
    let fixups ← (Array.range count).foldlM
      (fun done k => addFixup b h.machine done (first+10*k)) (Array.mkEmpty count)
    return { name, flags := withoutAlign flags, align := ← alignment flags, size, data, fixups,
             comdat := none }

/-- One row of the symbol table that is not an auxiliary record. -/
structure Row where
  /-- Counting auxiliary records. -/
  place : Nat
  name : String
  value : Nat
  /-- Counted from one, or 0, -1 or -2. -/
  sect : Int
  type : Nat
  storage : Nat
  aux : Nat
  deriving Inhabited

def Header.row (h : Header) (place : Nat) : Nat := h.table+place*h.width

/-- An ordinary object has 16 bits for the section number, of which only the
top 256 values are negative. -/
def sectionNumber (h : Header) (n : Nat) : Int :=
  if h.width == 20 then signed 4 n else if n ≤ 0xfeff then n else signed 2 n

def rowAt (b : ByteArray) (h : Header) (place : Nat) : Result Row := do
  let p := h.row place
  let name ← if (← field b p 4) == 0 then longName b h (← field b (p+4) 4) else shortName b p 8
  let n := h.width-18
  return { place, name, value := ← field b (p+8) 4
           sect := sectionNumber h (← field b (p+12) (2+n))
           type := ← field b (p+14+n) 2, storage := ← field b (p+16+n) 1
           aux := ← field b (p+17+n) 1 }

def rowsFrom (b : ByteArray) (h : Header) (place : Nat) (done : Array Row) : Result (Array Row) :=
  if place < h.rows then do
    let r ← label s!"symbol {place}" (rowAt b h place)
    require (place+r.aux < h.rows) s!"symbol {place}: truncated auxiliary records"
    rowsFrom b h (place+1+r.aux) (done.push r)
  else .ok done
termination_by h.rows-place

/-- For each symbol table row, the position of its symbol in `rows`. -/
def numbering (h : Header) (rows : Array Row) : Array Nat :=
  (rows.foldl (fun (t,k) r => (t.set! r.place k,k+1)) (Array.replicate h.rows rows.size,0)).1

/-- The symbol that a file calls row `place`. -/
def symbolOf (rows : Array Row) (numbers : Array Nat) (place : Nat) : Result Nat :=
  let k := numbers.getD place rows.size
  if (rows[k]?.map Row.place) = some place then .ok k
  else .error s!"reference to symbol row {place}, which has no symbol"

/-- A symbol of class IMAGE_SYM_CLASS_SECTION that no section defines makes
an empty one. Its value holds the flags. -/
def Row.declares (r : Row) : Bool := r.storage == 104 && r.sect == 0

/-- LLD keeps eight bytes of the name, and adds the flag for four-byte alignment to those that are there. The mark for many
relocations means nothing here. -/
def declared (r : Row) : Section where
  name := String.ofList (r.name.toList.take 8)
  flags := if r.value == 0 then 0xc0000040 else r.value &&& 0xfe0fffff
  align := some (if hasFlag r.value 8 then 1 else 2^((r.value/2^20%16 ||| 3)-1))
  size := 0
  data := .empty
  fixups := #[]
  comdat := none

/-- `slot` is the section that a declaring symbol makes. LLD refuses to use one whose name starts with a slash, as the names
in the string table do. -/
def locate (h : Header) (slot : Nat) (r : Row) : Result Location :=
  if r.declares then
    if r.name.toList.head? = some '/' then .error s!"declared section {r.name}" else .ok (.inside slot)
  else if 0 < r.sect then
    if r.sect ≤ h.sections then .ok (.inside (r.sect.toNat-1))
    else .error s!"no section {r.sect}"
  else if r.sect = 0 then .ok (if r.storage == 2 && r.value != 0 then .common else .undefined)
  else if r.sect = -1 then .ok .absolute
  else if r.sect = -2 then .ok .debug
  else .error s!"bad section number {r.sect}"

def symbolAt (b : ByteArray) (h : Header) (rows : Array Row) (numbers slots : Array Nat) (k : Nat) :
    Result Symbol := do
  let r := rows[k]!
  label s!"symbol {r.place} {r.name}" do
    let weak ← if r.storage == 105 then do
        require (0 < r.aux) "weak external without a fallback"
        let p := h.row (r.place+1)
        pure (some { fallback := ← symbolOf rows numbers (← field b p 4), search := ← field b (p+4) 4 })
      else pure none
    return { name := r.name, location := ← locate h slots[k]! r
             value := if r.declares then 0 else r.value
             storage := r.storage, function := r.type/16 % 16 == 2, weak }

def selection (code other : Nat) : Result Selection :=
  match code with
  | 1 => .ok .noDuplicates
  | 2 => .ok .any
  | 3 => .ok .sameSize
  | 4 => .ok .exactMatch
  | 5 => if other = 0 then .error "associative section without a parent" else .ok (.associative (other-1))
  | 6 => .ok .largest
  | 7 => .ok .newest
  | _ => .error s!"unknown COMDAT selection {code}"

/-- The first static symbol of a COMDAT section describes the group and the
next symbol in that section, if any, leads it. -/
def addComdat (b : ByteArray) (h : Header) (sections : Array Section) (rows : Array Row)
    (done : Array (Option Comdat)) (k : Nat) : Result (Array (Option Comdat)) := do
  let r := rows[k]!
  if r.sect ≤ 0 then return done
  let i := r.sect.toNat-1
  let some s := sections[i]? | return done
  if !hasFlag s.flags 0x1000 then return done
  match done.getD i none with
  | none =>
    if r.storage != 3 || r.aux == 0 then return done
    let p := h.row (r.place+1)
    let high ← if h.width == 20 then field b (p+16) 2 else pure 0
    let choice ← label s!"section {i+1} {s.name}" do
      selection (← field b (p+14) 1) ((← field b (p+12) 2)+2^16*high)
    return done.set! i (some { selection := choice, leader := none, length := ← field b p 4, checksum := ← field b (p+8) 4 })
  | some c =>
    match c.selection, c.leader with
    | .associative _, _ | _, some _ => return done
    | _, none => return done.set! i (some { c with leader := some k })

/-- Section `i` with its references renumbered and its COMDAT group. -/
def finishSection (sections : Array Section) (rows : Array Row) (numbers : Array Nat)
    (comdats : Array (Option Comdat)) (i : Nat) : Result Section := do
  let s := sections[i]!
  label s!"section {i+1} {s.name}" do
    let fixups ← s.fixups.mapM fun f => do return { f with target := ← symbolOf rows numbers f.target }
    return { s with fixups, comdat := comdats.getD i none }

def Comdat.fits (o : ObjectFile) (c : Comdat) : Bool :=
  c.leader.all (· < o.symbols.size) &&
  match c.selection with
  | .associative i => i < o.sections.size
  | _ => true

/-- Every reference inside the object has something to refer to. -/
def ObjectFile.check (o : ObjectFile) : Bool :=
  (o.sections.all fun s =>
    s.data.size ≤ s.size && s.comdat.all (·.fits o) &&
    s.fixups.all fun f => f.target < o.symbols.size && f.offset ≤ s.data.size) &&
  o.symbols.all fun s =>
    s.weak.all (·.fallback < o.symbols.size) &&
    match s.location with
    | .inside i => i < o.sections.size
    | _ => true

/-- The symbols that `.sxdata` sections list. -/
def handlersOf (sections : Array Section) (rows : Array Row) (numbers : Array Nat) : Result (Array Nat) := do
  let all ← (sections.filter (·.name == ".sxdata")).mapM fun s => label s.name do
    require (s.data.size%4 == 0) "incomplete list of exception handlers"
    (Array.range (s.data.size/4)).mapM fun i => do symbolOf rows numbers (← field s.data (4*i) 4)
  return all.flatten

def readObject (path : String) (b : ByteArray) : Result ObjectFile := do
  let h ← header b
  let found ← (Array.range h.sections).mapM (sectionAt b h)
  let rows ← rowsFrom b h 0 (Array.mkEmpty h.rows)
  let numbers := numbering h rows
  let comdats ← (Array.range rows.size).foldlM (addComdat b h found rows)
    (Array.replicate h.sections none)
  let slots := (rows.foldl (fun (t,n) r => (t.push n,if r.declares then n+1 else n))
    (Array.mkEmpty rows.size,h.sections)).1
  let symbols ← (Array.range rows.size).mapM (symbolAt b h rows numbers slots)
  let sections ← (Array.range h.sections).mapM (finishSection found rows numbers comdats)
  let handlers ← handlersOf sections rows numbers
  let o : ObjectFile := {
    handlers, path, machine := h.machine, symbols
    sections := sections ++ (rows.filter Row.declares).map declared
    directives := (sections.filter (·.name == ".drectve")).toList.map (spell ·.data)
    features := rows.foldl (fun v r => if r.sect == -1 && r.name == "@feat.00" then r.value else v) 0 }
  require o.check "inconsistent object"
  return o

/-- Drop one leading `?`, `@` or `_`. -/
def dropPrefix (name : String) : String :=
  match name.toList with
  | c :: cs => if c == '?' || c == '@' || c == '_' then String.ofList cs else name
  | [] => name

/-- What an import record's name type makes of its symbol name. -/
def exportedName (type : Nat) (symbol : String) (other : Option String) : Result String :=
  match type with
  | 1 => .ok symbol
  | 2 => .ok (dropPrefix symbol)
  | 3 => .ok (String.ofList ((dropPrefix symbol).toList.takeWhile (· != '@')))
  | 4 => match other with
    | some name => .ok name
    | none => .error "import record without its export name"
  | _ => .error s!"unknown import name type {type}"

def importKind : Nat → Result ImportKind
  | 0 => .ok .code
  | 1 => .ok .data
  | 2 => .ok .const
  | n => .error s!"unknown import type {n}"

/-- The parts between the zero bytes. -/
def pieces (b : ByteArray) : List String := (b.data.toList.splitOn 0).map fun part => spell ⟨part.toArray⟩

def readImport (path : String) (b : ByteArray) : Result ImportFile := do
  let machine ← machineOf (← field b 6 2)
  let names ← slice b 20 (← field b 12 4)
  let hint ← field b 16 2
  let type ← field b 18 2
  require (type < 32) "unknown import record flags"
  let kind ← importKind (type % 4)
  -- Every name ends in a zero byte, so the last part is empty.
  let symbol :: library :: rest := pieces names | .error "truncated import record"
  require (!rest.isEmpty && rest.getLast? == some "") "unterminated import record"
  require (!symbol.isEmpty && !library.isEmpty) "empty name in import record"
  let source ← if type/4 == 0 then pure (.ordinal hint) else do
    let name ← exportedName (type/4) symbol (if 1 < rest.length then rest.head? else none)
    require (!name.isEmpty) "empty name in import record"
    pure (.named name hint)
  return { path, machine, library, symbol, kind, source }

/-- Why the file is neither an object nor an import record, if it is not. -/
def foreign (b : ByteArray) : Option String :=
  if anonymous b then
    if isBig b || (b.extract 4 6).toList == [0,0] then none
    else some "an MSVC /GL object, which must be compiled first"
  else if (b.extract 0 4).toList == [0x42,0x43,0xc0,0xde] then
    some "LLVM bitcode, which must be compiled first"
  else if (b.extract 0 8).toList == [0,0,0,0,32,0,0,0] then some "a compiled resource file"
  else
    let word := Relr.Elf.number b 0 2
    if 20 ≤ b.size && (word == 0 || (machineOf word).isOk) then none
    else some "not a COFF object for a supported machine"

/-- An object or import record. The caller has checked `foreign`. -/
def readMember (path : String) (b : ByteArray) : Result Input :=
  label path do
    if anonymous b && !isBig b then return .import (← readImport path b)
    else return .object (← readObject path b)

end PeLink
