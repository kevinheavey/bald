import LinkStaticRelocations
import RelrByteStore

/-! A fixed executable or static PIE owns every TLS definition it uses.
Rewrite general-dynamic, local-dynamic, descriptor and initial-exec code
in the selected objects to local-exec before any address is assigned.
Each replacement has the length of the original sequence and its field
becomes an ordinary TPOFF relocation. An access in any other form keeps
its relocation, so that a later reader can use a slot or reject it. -/
namespace LinkReference.TlsLower
open LinkObjects LinkCrel Relr.Elf Relr.Elf.Objects

/-- mov %fs:0,%rax -/
def loadTP : List Nat := [0x64,0x48,0x8b,0x04,0x25,0,0,0,0]
/-- lea disp32(%rax),%rax, with a zero displacement -/
def addOffset : List Nat := [0x48,0x8d,0x80,0,0,0,0]

/-- The replacement starts `back` bytes before the relocated field. An
immediate names the position of the TPOFF32 field in `code`. -/
structure Form where
  back : Nat
  code : List Nat
  imm : Option Nat
  deriving DecidableEq, Repr

/-- How the paired relocation names __tls_get_addr. The offset is
relative to the field of the first relocation. -/
structure Callee where
  delta : Nat
  codes : List Nat
  addend : Nat
  deriving DecidableEq, Repr

/-- movabs $__tls_get_addr@PLTOFF,%rax; add %base,%rax; call *%rax -/
def largeCall : List Nat → Bool
  | 0x48::0xb8::_::_::_::_::_::_::_::_::rex::0x01::m::0xff::0xd0::_ =>
    (rex == 0x48 || rex == 0x4c) && m &&& 0xc7 == 0xc0
  | _ => false

def largeCallee : Callee := ⟨6,[31],0⟩

/-- `before` ends at the field and `after` starts at its end. The 66
prefix belongs to the small form alone. -/
def gdForm (before after : List Nat) : Option (Form × Callee) :=
  let small : Form := ⟨4,loadTP ++ addOffset,some 12⟩
  if before == [0x66,0x48,0x8d,0x3d] && after.take 4 == [0x66,0x66,0x48,0xe8] then
    some (small,⟨8,[2,4],2^64-4⟩)
  else if before == [0x66,0x48,0x8d,0x3d] && after.take 4 == [0x66,0x48,0xff,0x15] then
    some (small,⟨8,[9,41],2^64-4⟩)
  else if before.drop (before.length-3) == [0x48,0x8d,0x3d] && largeCall after then
    some (⟨3,loadTP ++ addOffset ++ [0x66,0x0f,0x1f,0x44,0,0],some 12⟩,largeCallee)
  else none

/-- The replacement padding matches GNU ld, including the 13-byte NOP
of the large code model. -/
def ldForm (before after : List Nat) : Option (Form × Callee) :=
  if before != [0x48,0x8d,0x3d] then none
  else if after.take 1 == [0xe8] then
    some (⟨3,[0x66,0x66,0x66] ++ loadTP,none⟩,⟨5,[2,4],2^64-4⟩)
  else if after.take 2 == [0xff,0x15] then
    some (⟨3,[0x66,0x66,0x66,0x66] ++ loadTP,none⟩,⟨6,[9,41],2^64-4⟩)
  else if largeCall after then
    some (⟨3,[0x66,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0] ++ loadTP,none⟩,largeCallee)
  else none

/-- A RIP-relative ModRM byte has mod 00 and rm 101. -/
def ripReg (m : Nat) : Option Nat := if m &&& 0xc7 == 5 then some (m >>> 3) else none

/-- mov name@GOTTPOFF(%rip),%reg loads the offset itself. An add uses
LEA except where RSP or R12 would need a SIB byte. -/
def ieForm : List Nat → Option Form
  | [rex,op,m] => do
    guard (rex == 0x48 || rex == 0x4c)
    let r ← ripReg m
    let high := rex >>> 2 &&& 1
    if op == 0x8b then return ⟨3,[0x48 + high,0xc7,0xc0+r,0,0,0,0],some 3⟩
    guard (op == 0x03)
    if r == 4 then return ⟨3,[0x48 + high,0x81,0xc4,0,0,0,0],some 3⟩
    return ⟨3,[rex + high,0x8d,0x80+9*r,0,0,0,0],some 3⟩
  | _ => none

/-- lea name@TLSDESC(%rip),%reg becomes a load of the offset. -/
def descForm : List Nat → Option Form
  | [rex,0x8d,m] => do
    guard (rex == 0x48 || rex == 0x4c)
    let r ← ripReg m
    return ⟨3,[0x48 + (rex >>> 2 &&& 1),0xc7,0xc0+r,0,0,0,0],some 3⟩
  | _ => none

/-- REX2 keeps R3 and R4 in bits 2 and 6. The replacement names the
register in ModRM.rm, whose extensions are bits 0 and 4. -/
def swapRex2 (p : Nat) := p &&& 8 ||| p >>> 2 &&& 0x11

def apxForm (op : Nat) : List Nat → Option Form
  | [0xd5,p,o,m] => do
    guard (o == op && p &&& 0xbb == 8)
    let r ← ripReg m
    return ⟨4,[0xd5,swapRex2 p,0xc7,0xc0+r,0,0,0,0],some 4⟩
  | _ => none

/-- Move the register from ModRM.reg to ModRM.rm in the EVEX form of
ADD. R3 and B3 are stored inverted, R4 is inverted and B4 is not. -/
def evexForm : List Nat → Option Form
  | [0x62,p0,p1,p2,op,m] => do
    guard ((op == 1 || op == 3) && p0 &&& 0x6f == 0x64 && p1 &&& 0x87 == 0x84 && p2 &&& 0xf3 == 0x10)
    let r ← ripReg m
    let base := 0xd4 ||| (p0 &&& 0x80) >>> 2 ||| ((p0 &&& 0x10) ^^^ 0x10) >>> 1
    return ⟨6,[0x62,base,p1,p2,0x81,0xc0+r,0,0,0,0],some 6⟩
  | _ => none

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
def pair (v : View) (x y : Row) : Option Change := do
  let a := x.record
  guard (a.addend == minusFour)
  let after := v.after a.offset 15
  let (f,c) ← match a.code with
    | 19 => (gdForm (v.before a.offset 4) after).or (gdForm (v.before a.offset 3) after)
    | 20 => ldForm (v.before a.offset 3) after
    | _ => none
  let b := y.record
  guard (b.offset == a.offset+c.delta && c.codes.contains b.code && b.addend == c.addend &&
    v.symbol b resolver && a.offset-f.back+f.code.length ≤ v.text.size)
  let start := a.offset-f.back
  return ⟨start,f.code,match f.imm with
    | some i => [erase x,local32 y (start+i) a.symbol]
    | none => [erase x,erase y]⟩

/-- DTPOFF fields in code follow a rewritten module base, which is now
the thread pointer. Data keeps its offset from the start of the block. -/
def single (v : View) (x : Row) : Option Change := do
  let a := x.record
  let convert := fun f : Form =>
    let start := a.offset-f.back
    let row := match f.imm with
      | some i => if v.symbol a moduleBase then erase x else local32 x (start+i) a.symbol
      | none => erase x
    Change.mk start f.code [row]
  match a.code with
  | 21 => return ⟨a.offset,[],[{x with record := {a with code := 23}}]⟩
  | 17 => return ⟨a.offset,[],[{x with record := {a with code := 18}}]⟩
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

def changes (v : View) : List Row → List Change
  | x::y::rest => match pair v x y with
    | some c => c :: changes v rest
    | none => (single v x).toList ++ changes v (y::rest)
  | [x] => (single v x).toList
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

def writes (b : ByteArray) (f : FileInfo) : List Relr.Store.Write :=
  (tables b f).flatMap fun (v,rs) => (changes v rs).flatMap (·.writes v.text)

/-- Rewriting must leave the section directory and the symbols alone,
even if a malformed input makes its tables overlap. -/
def same (f g : FileInfo) : Bool :=
  let section_ := fun s : Section => [s.index,s.kind,s.flags,s.start,s.size,s.link,s.info,s.stride]
  let symbol := fun s : Symbol => (s.name,[s.sect,s.info,s.other,s.value,s.size])
  g.table == f.table && g.sections.toList.map section_ == f.sections.toList.map section_ &&
    g.symbols.toList.map symbol == f.symbols.toList.map symbol

def lower (b : ByteArray) (f : FileInfo) : ResultOf (ByteArray × FileInfo) := do
  if !needed b f then return (b,f)
  need (StaticBytes.directory b f) "relocation directory overlaps section data"
  let some out := Relr.ByteStore.batch b (writes b f) | throw "invalid TLS relocation row"
  let g ← readInfoAs 8 1 out
  need (same f g) "changed symbols while relaxing TLS"
  return (out,g)

end LinkReference.TlsLower
