import LinkReferenceDynamicChainMemory

/-! Integer operands for the PIE interpreter. Only the actual base
register of a memory instruction can supply a checked object pointer.
Decode a register operation separately so a scalar cannot become a
pointer by arithmetic or by a partial register write. -/
namespace LinkReference.Dynamic.Compare.Chain
open Relr.Dynamic Relr.Elf
open Relr.Dynamic.Machine (Registers Input)
open Relr.Store (File)

inductive Arithmetic where
  | move | add | sub | inc | dec | mask | xor | test | cmp
  deriving DecidableEq

def Arithmetic.reads (op : Arithmetic) : Bool := op != .move
def Arithmetic.writes (op : Arithmetic) : Bool := op != .test && op != .cmp

/-- Arithmetic is truncated at the operand width. INC and DEC preserve
carry. A MOV leaves both modeled flags alone. -/
def calculate (r : Registers) (op : Arithmetic) (width a b : Nat) :=
  let m := 256^width
  let x := a%m
  let y := b%m
  let (z,c) := match op with
    | .move => (y,r.carry)
    | .inc => ((x+1)%m,r.carry)
    | .dec => ((x+m-1)%m,r.carry)
    | .add => ((x+y)%m,some (decide (m ≤ x+y)))
    | .sub | .cmp => ((x+m-y)%m,some (decide (x < y)))
    | .mask | .test => (x &&& y,some false)
    | .xor => (x ^^^ y,some false)
  (z,if op == Arithmetic.move then r else {r with zero := some (z == 0), carry := c})

structure Encoding where
  opcode : Nat
  width : Nat
  rex : Nat
  pos : Nat
  md : Nat

def encoding (mem : File) (pc : Nat) : Encoding :=
  let half := mem pc == 0x66
  let skip := if half then 1 else 0
  let r := mem (pc+skip)
  let rex := if 0x40 ≤ r && r < 0x50 then r else 0
  let pos := skip + (if rex == 0 then 0 else 1)
  let op := mem (pc+pos)
  let two := op == 0x0f
  let opcode := if two then 0xf00+mem (pc+pos+1) else op
  let p := pos+(if two then 3 else 2)
  let width := if [0x88,0xc6,0x80,0xfe].contains op then 1
    else if rex.testBit 3 then 8 else if half then 2 else 4
  ⟨opcode,width,rex,p,mem (pc+p-1)⟩

def Encoding.reg (e : Encoding) := e.md/8%8 + (e.rex/4%2)*8
def Encoding.base (e : Encoding) := e.md%8 + (e.rex%2)*8

/-- Return the offset and the number of bytes consumed. No SIB,
RIP-relative or negative displacements in the object-pointer subset. -/
def Encoding.displacement (e : Encoding) (mem : File) (pc : Nat) : Option (Nat × Nat) := do
  let mode := e.md/64
  guard (mode < 3 && e.md%8 != 4 && !(mode == 0 && e.md%8 == 5))
  let n := if mode == 0 then 0 else if mode == 1 then 1 else 4
  let d := peek n mem (pc+e.pos)
  guard (n == 0 || d < 2^(8*n-1))
  return (d,e.pos+n)

structure Operation where
  fn : Arithmetic
  src : Input
  size : Nat

/-- Destination is r/m. The REX prefix determines whether the low
byte of an argument register is available instead of AH through BH. -/
def Encoding.update (e : Encoding) (mem : File) (pc next : Nat) : Option Operation := do
  let ext := e.md/8%8
  let reg := Input.reg e.reg
  match e.opcode with
  | 0x88 | 0x89 =>
    guard (e.width != 1 || e.rex != 0 || e.reg < 4)
    return ⟨.move,reg,next⟩
  | 0x01 => return ⟨.add,reg,next⟩
  | 0x29 => return ⟨.sub,reg,next⟩
  | 0x21 => return ⟨.mask,reg,next⟩
  | 0x31 => return ⟨.xor,reg,next⟩
  | 0x39 => return ⟨.cmp,reg,next⟩
  | 0x85 => return ⟨.test,reg,next⟩
  | 0xff | 0xfe =>
    guard (ext < 2)
    return ⟨if ext == 0 then .inc else .dec,.imm 1,next⟩
  | 0xc6 | 0xc7 | 0x80 | 0x81 | 0x83 =>
    let op ← if e.opcode == 0xc6 || e.opcode == 0xc7 then do
        guard (ext == 0)
        pure Arithmetic.move
      else match ext with
        | 0 => some .add
        | 4 => some .mask
        | 5 => some .sub
        | 6 => some .xor
        | 7 => some .cmp
        | _ => none
    let n := if e.opcode == 0x83 then 1 else min 4 e.width
    return ⟨op,.imm (Machine.signed (8*n) (peek n mem (pc+next))),next+n⟩
  | _ => none

def registerArith (e : Encoding) (mem : File) (pc : Nat) (r : Registers) :
    Option (Nat × Registers) := do
  guard (e.md/64 == 3 && (e.width == 4 || e.width == 8))
  let (dst,op) ← match e.opcode with
    | 0x8b => some (e.reg,Operation.mk .move (.reg e.base) e.pos)
    | 0x03 => some (e.reg,Operation.mk .add (.reg e.base) e.pos)
    | 0x2b => some (e.reg,Operation.mk .sub (.reg e.base) e.pos)
    | 0x3b => some (e.reg,Operation.mk .cmp (.reg e.base) e.pos)
    | _ => do pure (e.base,← e.update mem pc e.pos)
  if op.fn == .xor && e.base == e.reg && e.opcode == 0x31 then
    return (op.size,← (r.flags 0 false).set dst 0)
  let x ← if op.fn.reads then r.get dst else some 0
  let (v,f) := calculate r op.fn e.width x (← r.load op.src)
  return (op.size,← if op.fn.writes then f.set dst v else some f)

inductive Access where
  | load (fn : Arithmetic) (width : Nat)
  | address
  | update (op : Operation)

structure Field where
  action : Access
  offset : Nat
  size : Nat

def field (e : Encoding) (mem : File) (pc : Nat) : Option Field := do
  let (off,n) ← e.displacement mem pc
  match e.opcode with
  | 0x8b | 0x03 | 0xfb6 | 0xfb7 =>
    guard (e.width ≥ 4)
    let width := if e.opcode == 0xfb6 then 1 else if e.opcode == 0xfb7 then 2 else e.width
    return ⟨.load (if e.opcode == 3 then .add else .move) width,off,n⟩
  | 0x8d =>
    guard (e.width ≥ 4)
    return ⟨.address,off,n⟩
  | _ =>
    let op ← e.update mem pc n
    return ⟨.update op,off,op.size⟩

end LinkReference.Dynamic.Compare.Chain
