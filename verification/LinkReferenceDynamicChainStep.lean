import LinkReferenceDynamicChain

/-! Integer execution with private return frames and checked pointers.
A pointer is a separate register value. It cannot be fabricated from
an integer, converted into an exit code or used outside its object. -/
namespace LinkReference.Dynamic.Compare.Chain
open Relr.Dynamic Relr.Elf
open Relr.Dynamic.Machine (Registers)

variable {j : Job} {b : ByteArray} {g : Group j b}

inductive Event where
  | call (ref provider : Scope.Key) (tailCall : Bool)
  | load (ref provider : Scope.Key) (offset width value : Nat)
  | ret (value : Nat)
  deriving DecidableEq

def Event.called : Event → Bool
  | .call .. => true
  | _ => false

structure Frame (g : Group j b) where
  area : Region g
  pc : Nat
  reserved : Nat := 0

structure Cpu (g : Group j b) where
  frame : Frame g
  stack : List (Frame g) := []
  regs : Registers := Exit.initial
  pointers : List (Nat × Target g) := []

/-- Overwriting an address with a scalar loses the address. Unknown
scalar inputs stay unknown throughout all partial register operations. -/
def Cpu.advance (c : Cpu g) (pc : Nat) (r : Registers) : Cpu g :=
  {c with frame.pc := pc, regs := r, pointers := c.pointers.filter (fun p => (r.get p.1).isNone)}

inductive Change (g : Group j b) where
  | halt (status : Nat)
  | more (events : List Event) (next : Cpu g)

def forget (r : Registers) (i : Nat) : Registers :=
  {r with get := fun j => if j == i then none else r.get j}

def transfer (m : View g) (c : Cpu g) (size : Nat) (tailCall : Bool) :
    Except String (Change g) := do
  let f := c.frame
  need (f.pc+size ≤ f.area.size && (!tailCall || f.reserved == 0)) "invalid call frame"
  let t ← follow m f.area f.pc size 2
  let stack := if tailCall then c.stack else {f with pc := f.pc+size}::c.stack
  return .more [.call t.reference t.provider tailCall]
    {frame := ⟨t.area,0,0⟩,stack,regs := Exit.arguments c.regs,
     pointers := c.pointers.filter (fun p => [7,6,2,1,8,9].contains p.1)}

structure Read where
  size : Nat
  dst : Nat
  src : Nat
  offset : Nat
  width : Nat
  add : Bool

/-- MOV or ADD from [reg+nonnegative displacement], without SIB.
Require a literal GOT load first to establish the base register. -/
def readAt (mem : Relr.Store.File) (pc : Nat) : Option Read := do
  let rex := mem pc
  let p := if 0x40 ≤ rex && rex < 0x50 then 1 else 0
  let op := mem (pc+p)
  guard (op == 0x8b || op == 3)
  let md := mem (pc+p+1)
  let mode := md/64
  guard (mode < 3 && md%8 != 4 && !(mode == 0 && md%8 == 5))
  let n := if mode == 0 then 0 else if mode == 1 then 1 else 4
  let d := peek n mem (pc+p+2)
  guard (n == 0 || d < 2^(8*n-1))
  let bits := if p == 0 then 0 else rex
  return ⟨p+2+n,md/8%8 + (bits/4%2)*8,md%8+(bits%2)*8,d,
    if bits.testBit 3 then 8 else 4,op == 3⟩

def loaded (r : Registers) (a : Read) (x : Nat) : Option Registers := do
  if !a.add then return ← r.set a.dst x
  let limit := 2^(8*a.width)
  let v := (← r.get a.dst)%limit+x
  let out := v%limit
  return ← (r.flags out (limit ≤ v)).set a.dst out

def readValue (m : View g) (c : Cpu g) (a : Read) : Except String (Change g) := do
  let some t := c.pointers.lookup a.src | throw "unsupported or incomplete execution"
  need (c.frame.pc+a.size ≤ c.frame.area.size) "incomplete data instruction"
  let v ← scalar m t.area a.offset a.width
  let some regs := loaded c.regs a v | throw "unknown data operand"
  return .more [.load t.reference t.provider a.offset a.width v]
    (c.advance (c.frame.pc+a.size) regs)

/-- The private stack can reserve or release alignment space. Code
cannot depend on its address, contents or the flags of an adjustment. -/
def adjust (c : Cpu g) (size n : Nat) (reserve : Bool) (regs : Registers) :
    Except String (Change g) := do
  let f := c.frame
  need (f.pc+size ≤ f.area.size && n > 0 && n ≤ 120 && n%8 == 0 &&
    (reserve || n ≤ f.reserved)) "invalid stack adjustment"
  let rest := if reserve then f.reserved+n else f.reserved-n
  return .more [] {c with frame := ⟨f.area,f.pc+size,rest⟩,regs}

def step (m : View g) (c : Cpu g) : Except String (Change g) := do
  let f := c.frame
  let pc := f.pc
  let text ← f.area.text m
  let mem := fun i => text.getD i 0
  let b := mem pc
  let pair := peek 2 mem pc
  if b == 0xe8 then return ← transfer m c 5 false
  if pair == 0x15ff || pair == 0x25ff then return ← transfer m c 6 (pair == 0x25ff)
  if b == 0xe9 && Machine.add (pc+5) (Machine.signed 32 (peek 4 mem (pc+1))) ≥ text.length then
    return ← transfer m c 5 true
  if [0x48,0x4c].contains b && mem (pc+1) == 0x8b && mem (pc+2) &&& 0xc7 == 5 then
    let dst := (mem (pc+2))/8%8 + (b/4%2)*8
    need (pc+7 ≤ text.length && (c.regs.set dst 0).isSome) "invalid GOT load"
    let t ← follow m f.area pc 7 1
    return .more [] {c with
      frame.pc := pc+7, regs := forget c.regs dst,
      pointers := (dst,t)::c.pointers.filter (·.1 != dst)}
  if let some a := readAt mem pc then return ← readValue m c a
  if pair == 0x8348 && [0xec,0xc4].contains (mem (pc+2)) then
    return ← adjust c 4 (mem (pc+3)) (mem (pc+2) == 0xec) {get := c.regs.get}
  if b == 0x50 then return ← adjust c 1 8 true c.regs
  if b == 0x59 then
    return ← adjust {c with pointers := c.pointers.filter (·.1 != 1)} 1 8 false (forget c.regs 1)
  match Exit.step text pc c.regs with
  | some (.next p r) => return .more [] (c.advance p r)
  | some (.exit n) => return .halt n
  | some (.ret v) =>
    let parent::stack := c.stack | throw "return without a caller"
    need (f.reserved == 0) "unbalanced stack at return"
    return .more [.ret v] {frame := parent,stack,regs := Exit.returned v}
  | _ => throw "unsupported or incomplete execution"

end LinkReference.Dynamic.Compare.Chain
