/-! The x86-64 code sequences that reach a thread-local variable, and
their local-exec replacements. Each has the length of the original.
These functions read only instruction bytes, so any linker can use them. -/
namespace LinkReference.TlsLower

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

/-- Bald computes the module base by subtraction. Its GNU flavor does
so for the large model alone and subtracts zero, which leaves the thread
pointer. Its LLD flavor subtracts the distance `gap` to the start of the
block, and later offsets stay relative to that start. Only an audit of
an existing file asks for these forms. -/
def subForm (gap : Nat) (before after : List Nat) : Option (Form × Callee) :=
  let sub := [0x48,0x2d] ++ (List.range 4).map fun i => gap / 256^i % 256
  if before != [0x48,0x8d,0x3d] || gap ≥ 2^31 then none
  else if largeCall after then
    some (⟨3,loadTP ++ sub ++ [0x0f,0x1f,0x80,0,0,0,0],none⟩,largeCallee)
  else if gap == 0 then ldForm before after
  else if after.take 1 == [0xe8] then
    some (⟨3,[0x31,0xc0,0x64,0x48,0x8b,0] ++ sub,none⟩,⟨5,[2,4],2^64-4⟩)
  else if after.take 2 == [0xff,0x15] then
    some (⟨3,[0x48,0x31,0xc0,0x64,0x48,0x8b,0] ++ sub,none⟩,⟨6,[9,41],2^64-4⟩)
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

end LinkReference.TlsLower
