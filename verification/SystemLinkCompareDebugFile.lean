import CoreLinkLayout
import LinkFinishStage

/-! Read a finished file by its section headers, for the parts of it that no
loader reads. -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- Why a file was not accepted. A file or command that the checker cannot
handle says nothing about the linker. -/
inductive Problem where
  | wrong (part detail : String)
  | unsupported (detail : String)
  deriving Inhabited

abbrev Check := Except Problem

def Problem.text : Problem → String
  | .wrong part detail => s!"wrong {part}: {detail}"
  | .unsupported detail => s!"unsupported: {detail}"

def Problem.status : Problem → UInt32
  | .wrong .. => 1
  | .unsupported _ => 2

/-- Fail unless `ok` holds. `part` says which part of the file is to blame. -/
def must (ok : Bool) (part detail : String) : Check Unit := if ok then .ok () else .error (.wrong part detail)

def wrong (part detail : String) : Check α := .error (.wrong part detail)
def unsupported (detail : String) : Check α := .error (.unsupported detail)

/-- The same, with a proof for the report. -/
def mustHold (p : Prop) [Decidable p] (part detail : String) : Check (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error (.wrong part detail)

/-- An error in reading the finished file. -/
def reading (part : String) (r : ResultOf α) : Check α := r.mapError (.wrong part)

/-- An error in something that is not the finished file. -/
def given (r : ResultOf α) : Check α := r.mapError .unsupported

def text (n : Name) : String := (String.fromUTF8? n).getD (toString n.data)

def isPrefixOf (p : String) (n : Name) : Bool := hasPrefix n p

/-! ## Files -/

structure File where
  bytes : ByteArray
  rows : Array Row
  programs : List Program

namespace File

/-- The contents of a section, which are empty if it has none in the file. -/
def data (f : File) (r : Row) : ByteArray := if r.kind == 8 then .empty else f.bytes.extract r.start (r.start+r.size)

def read (b : ByteArray) : Check File := do
  let u := number b
  must (b.size ≥ 64 && u 0 4 == 0x464c457f && u 4 1 == 2 && u 5 1 == 1 && u 58 2 == 64) "file" "expected a little-endian ELF64 file"
  let sh := u 40 8
  if sh == 0 then unsupported "a file without section headers"
  must (sh ≥ 64 && sh+64 ≤ b.size) "section headers" "outside the file"
  let count := Objects.sectionCount b
  must (count > 0 && sh+64*count ≤ b.size) "section headers" "outside the file"
  let names := Objects.sectionNames b
  must (names < count) "section headers" "missing name table"
  let row := sh+64*names
  let (start,stop) := (u (row+24) 8,u (row+24) 8+u (row+32) 8)
  must (stop ≤ b.size) "section headers" "name table outside the file"
  let mut rows := #[]
  for i in [:count] do
    let p := sh+64*i
    let name ← if i == 0 then pure .empty else reading "section headers" (cstring b (start+u p 4) stop)
    let r : Row := ⟨name,u (p+4) 4,u (p+8) 8,u (p+16) 8,u (p+24) 8,u (p+32) 8,u (p+40) 4,u (p+44) 4,u (p+48) 8,u (p+56) 8⟩
    must (i == 0 || r.kind == 8 || r.start+r.size ≤ b.size) "section headers" s!"{text name} is outside the file"
    rows := rows.push r
  let n := u 56 2
  must (n == 0 || u 54 2 == 56 && u 32 8+56*n ≤ b.size) "program headers" "outside the file"
  return ⟨b,rows,LinkFinish.programs b⟩

def kind (f : File) : Nat := number f.bytes 16 2
def entry (f : File) : Nat := number f.bytes 24 8

def all (f : File) (name : String) : List Row := f.rows.toList.filter (·.name == ascii name)

/-- The only section with this name. -/
def find? (f : File) (name : String) : Check (Option Row) :=
  match f.all name with
  | [] => .ok none
  | [r] => .ok (some r)
  | _ => wrong "section headers" s!"several sections with the name {name}"

/-- The place in the file of `n` bytes at an address, if the loader maps them
from there with these permissions. -/
def offset (f : File) (a n flags : Nat) : Option Nat :=
  (f.programs.find? fun s => s.kind == 1 && s.flags &&& flags == flags && s.vaddr ≤ a && a+n ≤ s.vaddr+s.filesz).map
    fun s => s.offset+(a-s.vaddr)

/-- Whether all these bytes come after the stored part of a segment. -/
def zeros (f : File) (a n : Nat) : Bool :=
  f.programs.any fun s => s.kind == 1 && s.vaddr ≤ a && a+n ≤ s.vaddr+s.memsz && s.vaddr+s.filesz ≤ a

def tlsBase (f : File) : Nat := ((f.programs.find? (·.kind == 7)).map (·.vaddr)).getD 0

/-- Rows of the static symbol table. Reserved section numbers are 2^32 and up. -/
def symbols (f : File) : Check (Array Symbol) := do
  let tables := f.rows.toList.filter (·.kind == 2)
  must (tables.length ≤ 1) "symbol table" "several tables"
  let some t := tables.head? | return #[]
  must (t.stride == 24 && t.size % 24 == 0 && t.link < f.rows.size) "symbol table" "invalid header"
  must ((f.rows[t.link]?).any (·.kind == 3)) "symbol table" "missing names"
  reading "symbol table" (Image.symbols ⟨f.bytes,f.rows,0⟩)

end File

/-- `n` bytes of `b` from `p`, or none if they are not there. -/
def part (b : ByteArray) (p n : Nat) : Option ByteArray := if p+n ≤ b.size then some (b.extract p (p+n)) else none

/-- The string at `p`, without the zero that ends it. -/
def stringAt (b : ByteArray) (p : Nat) : Option Name :=
  let stop := CoreLink.findZero b p b.size
  if p < b.size && stop < b.size then some (b.extract p stop) else none

/-- All strings of a table. The last one has to end. -/
def strings (b : ByteArray) : Option (Array Name) := Id.run do
  let mut out := #[]
  let mut start := 0
  for i in [:b.size] do
    if b.get! i == 0 then
      out := out.push (b.extract start i)
      start := i+1
  return if start == b.size then some out else none

end SystemLink.Debug
