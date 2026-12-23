import LinkReferenceDynamicChainOperand
import LinkReferenceDynamicChainStartup

/-! Integer execution with private return frames and checked pointers.
A pointer is a separate register value. It cannot be fabricated from
an integer, converted into an exit code or used outside its object. -/
namespace LinkReference.Dynamic.Compare.Chain
open Relr.Dynamic Relr.Elf
open Relr.Dynamic.Machine (Registers)

variable {src : Source} {files : List Source} {g : Loaded src files}

inductive Phase where
  | enter (key : Startup.Key)
  | leave
  deriving DecidableEq

inductive Event where
  | startup (phase : Phase)
  | voidReturn
  | call (ref provider : Scope.Key) (tailCall : Bool)
  | load (ref provider : Scope.Key) (offset width value : Nat)
  | store (ref provider : Scope.Key) (offset width value : Nat) (bytes : List Edit)
  | ret (value : Nat)
  deriving DecidableEq

def Event.phase : Event → Option Phase
  | .startup p => some p
  | _ => none

def Event.called : Event → Bool
  | .call .. => true
  | _ => false

structure Frame (g : Loaded src files) where
  area : Region g
  pc : Nat
  reserved : Nat := 0

structure Cpu (g : Loaded src files) where
  frame : Frame g
  stack : List (Frame g) := []
  regs : Registers := Exit.initial
  pointers : List (Nat × Target g) := []
  heap : Heap := []
  pending : List (Startup.Launch g) := []
  /-- Resume the original entry after returning to the loader. -/
  resume : Option (Frame g) := none
  /-- The symbol table and extents are fixed for the whole execution. -/
  labels : {a : Catalog // a = catalog g} := ⟨catalog g,rfl⟩

/-- Overwriting an address with a scalar loses the address. Unknown
scalar inputs stay unknown throughout all partial register operations. -/
def Cpu.advance (c : Cpu g) (pc : Nat) (r : Registers) : Cpu g :=
  {c with frame.pc := pc, regs := r, pointers := c.pointers.filter (fun p => (r.get p.1).isNone)}

inductive Change (g : Loaded src files) where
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
    {frame := ⟨t.area,0,0⟩,stack,regs := Exit.arguments c.regs,labels := c.labels,
     pointers := c.pointers.filter (fun p => [7,6,2,1,8,9].contains p.1)}

def pointer (c : Cpu g) (t : Target g) (dst size : Nat) : Except String (Change g) := do
  need (c.frame.pc+size ≤ c.frame.area.size && (c.regs.set dst 0).isSome && t.offset ≤ t.area.size)
    "invalid pointer instruction"
  return .more [] {c with
    frame.pc := c.frame.pc+size, regs := forget c.regs dst,
    pointers := (dst,t)::c.pointers.filter (·.1 != dst)}

private def loadEvent (t : Target g) (off n v : Nat) :=
  Event.load t.reference t.provider off n v

def updateField (m : View g) (c : Cpu g) (t : Target g) (op : Operation) (off width : Nat) :
    Except String (Change g) := do
  let some y := c.regs.load op.src | throw "unknown store operand"
  let (x,events) ← if op.fn.reads then do
      let v ← readScalar m c.heap t.area off width
      pure (v,[loadEvent t off width v])
    else pure (0,[])
  let (v,r) := calculate c.regs op.fn width x y
  let next := c.advance (c.frame.pc+op.size) r
  if !op.fn.writes then return .more events next
  let o := t.area.file.val
  let p := t.area.base+off
  need (off+width ≤ t.area.size && decide (Writable o p width))
    "write outside writable object or into loader storage"
  let bytes := edits c.labels.val o.dir.soname p width v
  need (bytes.indexed.all fun (i,byte) => byte.names.contains ⟨t.provider,off+i⟩)
    "ambiguous destination object"
  return .more (events ++ [.store t.reference t.provider off width v bytes]) next

def access (m : View g) (c : Cpu g) (e : Encoding) (a : Field) : Except String (Change g) := do
  let next := c.frame.pc+a.size
  need (next ≤ c.frame.area.size) "incomplete data instruction"
  if let .address := a.action then
    if let some t := c.pointers.lookup e.base then
      need (e.width == 8) "narrowed object pointer"
      return ← pointer c {t with offset := t.offset+a.offset} e.reg a.size
    let some x := c.regs.get e.base | throw "unknown address operand"
    let some r := c.regs.set e.reg ((x+a.offset)%256^e.width) | throw "unsupported register"
    return .more [] (c.advance next r)
  let some t := c.pointers.lookup e.base | throw "unsupported or incomplete execution"
  let off := t.offset+a.offset
  match a.action with
  | .address => throw "expected a memory operation"
  | .update op => updateField m c t op off e.width
  | .load fn width =>
    let v ← readScalar m c.heap t.area off width
    let some x := (if fn.reads then c.regs.get e.reg else some 0) | throw "unknown data operand"
    let (y,r) := calculate c.regs fn e.width x v
    let some regs := r.set e.reg y | throw "unsupported register"
    return .more [loadEvent t off width v] (c.advance next regs)

/-- The private stack can reserve or release alignment space. Code
cannot depend on its address, contents or the flags of an adjustment. -/
def adjust (c : Cpu g) (size n : Nat) (reserve : Bool) (regs : Registers) :
    Except String (Change g) := do
  let f := c.frame
  need (f.pc+size ≤ f.area.size && n > 0 && n ≤ 120 && n%8 == 0 &&
    (reserve || n ≤ f.reserved)) "invalid stack adjustment"
  let rest := if reserve then f.reserved+n else f.reserved-n
  return .more [] {c with frame := ⟨f.area,f.pc+size,rest⟩,regs}

def instruction (m : View g) (c : Cpu g) (text : List Nat) : Except String (Change g) := do
  let f := c.frame
  let pc := f.pc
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
    return ← pointer c t dst 7
  if pair == 0x8348 && [0xec,0xc4].contains (mem (pc+2)) then
    return ← adjust c 4 (mem (pc+3)) (mem (pc+2) == 0xec) {get := c.regs.get}
  if b == 0x50 then return ← adjust c 1 8 true c.regs
  if b == 0x59 then
    return ← adjust {c with pointers := c.pointers.filter (·.1 != 1)} 1 8 false (forget c.regs 1)
  let e := encoding mem pc
  if let some a := field e mem pc then return ← access m c e a
  if e.md/64 == 3 && e.width == 8 && (e.opcode == 0x89 || e.opcode == 0x8b) then
    let (src,dst) := if e.opcode == 0x89 then (e.reg,e.base) else (e.base,e.reg)
    if let some t := c.pointers.lookup src then return ← pointer c t dst e.pos
  if let some (n,r) := registerArith e mem pc c.regs then
    need (pc+n ≤ text.length) "incomplete register instruction"
    return .more [] (c.advance (pc+n) r)
  if b == 0xc3 && c.resume.isSome && (c.regs.get 0).isNone then
    let parent::stack := c.stack | throw "return without a caller"
    need (f.reserved == 0) "unbalanced stack at return"
    return .more [.voidReturn] {frame := parent,stack,labels := c.labels}
  match Exit.step text pc c.regs with
  | some (.next p r) => return .more [] (c.advance p r)
  | some (.exit n) => return .halt n
  | some (.ret v) =>
    let parent::stack := c.stack | throw "return without a caller"
    need (f.reserved == 0) "unbalanced stack at return"
    return .more [.ret v] {frame := parent,stack,regs := Exit.returned v,labels := c.labels}
  | _ => throw "unsupported or incomplete execution"

/-- An ordinary instruction can neither emit a loader event nor change
the startup continuation, even across tail calls and nested returns. -/
def regular (m : View g) (c : Cpu g) (text : List Nat) : Except String (Change g) := do
  match ← instruction m c text with
  | .halt n =>
    need c.resume.isNone "exit during startup callback"
    return .halt n
  | .more xs t =>
    need ((xs.filterMap Event.phase).isEmpty) "invalid instruction phase"
    return .more xs {t with resume := c.resume, pending := c.pending}

/-- Calls inside a constructor use the ordinary instruction decoder.
Only an outer RET returns control to the loader. The next callback and
the entry receive fresh registers and a fresh private stack. -/
def execute (m : View g) (c : Cpu g) : Except String (Change g) := do
  if c.resume.isNone then
    if let a::rest := c.pending then
      return .more [.startup (.enter a.key)]
        {frame := ⟨a.area,a.pc,0⟩,pending := rest,resume := some c.frame,labels := c.labels}
  let text ← c.frame.area.text m
  if let some root := c.resume then
    if c.stack.isEmpty && text[c.frame.pc]? == some 0xc3 then
      need (c.frame.reserved == 0) "unbalanced stack at startup return"
      return .more [.startup .leave] {frame := root,pending := c.pending,labels := c.labels}
  regular m c text

def Event.edits : Event → List Edit
  | .store _ _ _ _ _ ws => ws
  | _ => []

def updates (xs : List Event) := xs.flatMap Event.edits

/-- This is the only point where the interpreter changes object
memory. All other instructions, calls and returns carry it forward. -/
def step (m : View g) (c : Cpu g) : Except String (Change g) := do
  match ← execute m c with
  | .halt n => return .halt n
  | .more xs t =>
    let ws := updates xs
    if ∀ e ∈ ws, ApprovedIn g c.labels.val e then
      return .more xs {t with heap := commit c.labels.val ws c.heap}
    throw "invalid object byte in execution trace"

end LinkReference.Dynamic.Compare.Chain
