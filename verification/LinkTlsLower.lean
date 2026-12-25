import LinkStaticRelocations
import LinkTlsForms
import RelrByteStore

/-! A fixed executable or static PIE owns every TLS definition it uses.
Rewrite general-dynamic, local-dynamic, descriptor and initial-exec code
in the selected objects to local-exec before any address is assigned.
Each replacement has the length of the original sequence and its field
becomes an ordinary TPOFF relocation. An access in any other form keeps
its relocation, so that a later reader can use a slot or reject it. -/
namespace LinkReference.TlsLower
open LinkObjects LinkCrel Relr.Elf Relr.Elf.Objects

def resolver := LinkReserved.ascii "__tls_get_addr"
def moduleBase := LinkReserved.ascii "_TLS_MODULE_BASE_"

/-- The input bytes, decoded relocation rows and symbols of one section. -/
structure View where
  bytes : ByteArray
  file : FileInfo
  text : Section

def View.read (v : View) (p n : Nat) : List Nat :=
  if p+n ≤ v.text.size then Relr.Store.read (Relr.Elf.bytes v.bytes) (v.text.start+p) n else []

def View.before (v : View) (p n : Nat) := if n ≤ p then v.read (p-n) n else []
def View.after (v : View) (p n : Nat) := v.read (p+4) (min n (v.text.size-(p+4)))

def View.symbol (v : View) (r : Record) (name : List Nat) :=
  v.file.symbols[r.symbol]?.any fun s => s.sect == 0 && s.name == name

/-- A row keeps its file position, so the table never changes size. -/
structure Row where
  pos : Nat
  record : Record

structure Change where
  start : Nat
  code : List Nat
  rows : List Row

/-- A NONE row with symbol zero is neither a field nor a dependency. -/
def erase (r : Row) : Row := {r with record := ⟨r.record.offset,0,0,0⟩}
def local32 (r : Row) (offset symbol : Nat) : Row := {r with record := ⟨offset,symbol,23,0⟩}

def minusFour := 2^64-4

/-- The resolver call must be the next row of the table. Reuse that row
for the TPOFF32 field, which lies inside the rewritten call. -/
def pair (gap : Option Nat) (v : View) (x y : Row) : Option Change := do
  let a := x.record
  guard (a.addend == minusFour)
  let after := v.after a.offset 15
  let (f,c) ← match a.code with
    | 19 => (gdForm (v.before a.offset 4) after).or (gdForm (v.before a.offset 3) after)
    | 20 => (gap.elim ldForm subForm) (v.before a.offset 3) after
    | _ => none
  let b := y.record
  guard (b.offset == a.offset+c.delta && c.codes.contains b.code && b.addend == c.addend &&
    v.symbol b resolver && a.offset-f.back+f.code.length ≤ v.text.size)
  let start := a.offset-f.back
  return ⟨start,f.code,match f.imm with
    | some i => [erase x,local32 y (start+i) a.symbol]
    | none => [erase x,erase y]⟩

/-- DTPOFF fields in code follow a rewritten module base, which is now
the thread pointer. Data keeps its offset from the start of the block.
So does code if the module base stays there, at a nonzero `gap`. -/
def single (gap : Option Nat) (v : View) (x : Row) : Option Change := do
  let a := x.record
  let convert := fun f : Form =>
    let start := a.offset-f.back
    match f.imm with
    | some i =>
      if v.symbol a moduleBase then
        let low := (List.range 4).map fun k => (2^32 - gap.getD 0) / 256^k % 256
        ⟨start,f.code.take i ++ low ++ f.code.drop (i+4),[erase x]⟩
      else Change.mk start f.code [local32 x (start+i) a.symbol]
    | none => ⟨start,f.code,[erase x]⟩
  match a.code with
  | 21 =>
    guard (gap.getD 0 == 0)
    return ⟨a.offset,[],[{x with record := {a with code := 23}}]⟩
  | 17 =>
    guard (gap.getD 0 == 0)
    return ⟨a.offset,[],[{x with record := {a with code := 18}}]⟩
  | 35 =>
    guard (v.read a.offset 2 == [0xff,0x10])
    return ⟨a.offset,[0x66,0x90],[erase x]⟩
  | code =>
    guard (a.addend == minusFour && a.offset+4 ≤ v.text.size)
    convert <$> match code with
      | 22 => ieForm (v.before a.offset 3)
      | 34 => descForm (v.before a.offset 3)
      | 44 => apxForm 0x8b (v.before a.offset 4)
      | 45 => apxForm 0x8d (v.before a.offset 4)
      | 50 => evexForm (v.before a.offset 6)
      | _ => none

def changes (gap : Option Nat) (v : View) : List Row → List Change
  | x::y::rest => match pair gap v x y with
    | some c => c :: changes gap v rest
    | none => (single gap v x).toList ++ changes gap v (y::rest)
  | [x] => (single gap v x).toList
  | [] => []

/-- The rows after the rewriting, in their order. -/
def rewritten (gap : Option Nat) (v : View) : List Row → List Row
  | x::y::rest => match pair gap v x y with
    | some c => c.rows ++ rewritten gap v rest
    | none => ((single gap v x).map Change.rows).getD [x] ++ rewritten gap v (y::rest)
  | [x] => ((single gap v x).map Change.rows).getD [x]
  | [] => []

def tlsCode (c : Nat) := [17,19,20,21,22,34,35,44,45,50].contains c

def rowsAt (b : ByteArray) (t : Section) : List Row :=
  (List.range (t.size/24)).map fun i => ⟨t.start+24*i,StaticRelocations.row b (t.start+24*i)⟩

/-- Only allocated x86-64 code uses these instruction sequences. -/
def tables (b : ByteArray) (f : FileInfo) : List (View × List Row) :=
  f.sections.toList.filterMap fun t => do
    guard (t.kind == 4 && t.stride == 24 && t.start+t.size ≤ b.size)
    let s ← f.sections[t.info]?
    guard (s.kind == 1 && s.flags &&& 6 == 6 && s.start+s.size ≤ b.size)
    let rs := rowsAt b t
    guard (rs.any fun r => tlsCode r.record.code)
    return (⟨b,f,s⟩,rs)

def needed (b : ByteArray) (f : FileInfo) := !(tables b f).isEmpty

def Row.write (r : Row) : Relr.Store.Write :=
  let x := r.record
  ⟨r.pos,Relr.octets 8 x.offset ++ Relr.octets 4 x.code ++ Relr.octets 4 x.symbol ++ Relr.octets 8 x.addend⟩

def Change.writes (c : Change) (text : Section) : List Relr.Store.Write :=
  ⟨text.start+c.start,c.code⟩ :: c.rows.map Row.write

def writes (b : ByteArray) (f : FileInfo) (gap : Option Nat := none) : List Relr.Store.Write :=
  (tables b f).flatMap fun (v,rs) => (changes gap v rs).flatMap (·.writes v.text)

/-- What the rows of a table for loaded contents become. -/
def results (b : ByteArray) (f : FileInfo) (gap : Option Nat) (t s : Section) : List Row :=
  if s.kind == 1 && s.flags &&& 6 == 6 && s.start+s.size ≤ b.size then rewritten gap ⟨b,f,s⟩ (rowsAt b t) else rowsAt b t

/-- All rows of these tables are in the output as planned. In a malformed input a table can overlap another section that is rewritten. -/
def planned (b : ByteArray) (f : FileInfo) (gap : Option Nat) (out : ByteArray) : Bool :=
  f.sections.toList.all fun t => !(t.kind == 4 && t.stride == 24 && t.start+t.size ≤ b.size) || (f.sections[t.info]?).all fun s =>
    s.flags &&& 2 == 0 || (results b f gap t s).all fun r => StaticRelocations.row out r.pos == r.record

/-- Rewriting must leave the section directory and the symbols alone,
even if a malformed input makes its tables overlap. -/
def same (f g : FileInfo) : Bool :=
  let section_ := fun s : Section => [s.index,s.kind,s.flags,s.start,s.size,s.link,s.info,s.stride]
  let symbol := fun s : Symbol => (s.name,[s.sect,s.info,s.other,s.value,s.size])
  g.table == f.table && g.sections.toList.map section_ == f.sections.toList.map section_ &&
    g.symbols.toList.map symbol == f.symbols.toList.map symbol

def lower (b : ByteArray) (f : FileInfo) (gap : Option Nat := none) : ResultOf (ByteArray × FileInfo) := do
  if !needed b f then return (b,f)
  need (StaticBytes.directory b f) "relocation directory overlaps section data"
  let some out := Relr.ByteStore.batch b (writes b f gap) | throw "invalid TLS relocation row"
  let g ← readInfoAs 8 1 out
  need (same f g) "changed symbols while relaxing TLS"
  need (Edited.moved b out) "relaxing TLS changed another section"
  need (planned b f gap out) "relaxing TLS changed other relocations"
  return (out,g)

end LinkReference.TlsLower
