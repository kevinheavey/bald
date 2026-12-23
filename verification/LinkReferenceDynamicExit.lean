import DynMachine
import LinkReferenceDynamicCompareCode

/-! Execute an integer-only freestanding caller and its imported leaf
functions. Instruction locations are offsets within the checked code.
Only relative control flow and register-based arithmetic are accepted.
An external call consumes exactly one independently checked operand. -/
namespace LinkReference.Dynamic.Compare.Exit
open Relr.Dynamic
open Relr.Dynamic.Machine (Registers)

inductive Step where
  | next (pc : Nat) (regs : Registers)
  | call (size : Nat)
  | ret (value : Nat)
  | exit (status : Nat)

/-- System V integer arguments only. The caller may rely only on RAX
after the return. Flags and other volatile registers become unknown. -/
def arguments (regs : Registers) : Registers :=
  {get := fun i => if [7,6,2,1,8,9].contains i then regs.get i else none}

def returned (v : Nat) : Registers := {get := fun i => if i == 0 then some v else none}

def initial : Registers := {get := fun _ => none}

def step (code : List Nat) (pc : Nat) (regs : Registers) : Option Step := do
  let m := fun i => code.getD i 0
  if m pc == 0xe8 then
    guard (pc+5 ≤ code.length)
    return .call 5
  if Relr.Elf.peek 2 m pc == 0x15ff then
    guard (pc+6 ≤ code.length)
    return .call 6
  if Relr.Elf.peek 2 m pc == 0x050f then
    guard (pc+2 ≤ code.length && [60,231].contains (← regs.get 0))
    return .exit ((← regs.get 7)%256)
  -- MOV r32,r32 zero-extends its result.
  if m pc == 0x89 then
    let md := m (pc+1)
    guard (pc+2 ≤ code.length && md/64 == 3)
    let v ← regs.get (md/8%8)
    return .next (pc+2) (← regs.set (md%8) (v%2^32))
  let ins ← Machine.decode m pc
  guard (0 < ins.size && pc+ins.size ≤ code.length)
  match ins.op with
  | .ret => return .ret (← regs.get 0)
  | .binary .. | .nop | .lea _ (.based ..) | .branch .. | .cmov .. =>
    let change ← Machine.evaluate ⟨[],[],[]⟩ ⟨some pc,regs,[],m⟩ (pc+ins.size) ins.op
    let .continueAt next := change.flow | none
    guard change.put.isNone
    return .next next change.regs
  | _ => none

def leaf (code : List Nat) : Nat → Nat → Registers → Option Nat
  | 0, _, _ => none
  | fuel+1, pc, regs =>
    match step code pc regs with
    | some (.next p r) => leaf code fuel p r
    | some (.ret v) => some v
    | _ => none

abbrev Result := List Code.Function × Nat

def run {α : Type} (calls : (pc size : Nat) → α → Bool) (code : List Nat) (table : List (α × Code.Function)) :
    Nat → Nat → Registers → Option Result
  | 0, _, _ => none
  | fuel+1, pc, regs =>
    match step code pc regs with
    | some (.next p r) => run calls code table fuel p r
    | some (.call size) => do
      let (_,f) ← table.find? (fun t => calls pc size t.1)
      let v ← leaf f.body fuel 0 (arguments regs)
      let (trace,status) ← run calls code table fuel (pc+size) (returned v)
      return (f::trace,status)
    | some (.exit status) => some ([],status)
    | _ => none

/-- Only a loader group without startup hooks can be replayed from
the file's entry point without also modeling constructors. -/
def noHooks (os : List Dso) : Bool :=
  os.all fun o => [12,25,32].all fun k => (o.dir.ts.lookup k).isNone

def observe {src : Source} {files : List Source} [c : Code.Caller src files] (g : Loaded src files)
    (targets : List Code.Function) (fuel : Nat) : Except String Result := do
  Relr.Elf.need (noHooks g.objects) "unsupported startup hooks"
  let (size,start) ← c.entry
  let code := fetch g.main g.main.mem
  let base ← c.locate g.main code
  Relr.Elf.need (Relr.Elf.number src.bytes 24 8 == base+start) "incorrect entry address"
  let text ← code base size
  let some result := run c.calls text (c.operands.zip targets) fuel start initial
    | throw "unsupported or incomplete execution"
  return result

/-- Two programs, each with its own libraries, call the same functions and stop with the
same status. -/
structure Twin {src dst : Source} {files others : List Source} [Code.Caller src files] [Code.Caller dst others]
    (left : Loaded src files) (right : Loaded dst others) (status : Nat) extends Code.Twin left right where
  trace : List Code.Function
  invoked : trace ≠ []
  one : observe left values 1024 = .ok (trace,status)
  two : observe right values 1024 = .ok (trace,status)

structure Agreement (j : Job) (b : ByteArray) (libs : List InputFile) (status : Nat)
    extends Code.Agreement j b libs where
  trace : List Code.Function
  invoked : trace ≠ []
  first : observe left values 1024 = .ok (trace,status)
  second : observe right values 1024 = .ok (trace,status)

def compare (j : Job) (other : ByteArray) (libs : List InputFile) (status : Nat) :
    Except String (Agreement j other libs status) := do
  let a ← Code.compare j other libs
  match l : observe a.left a.values 1024, r : observe a.right a.values 1024 with
  | .error e,_ | _,.error e => throw e
  | .ok (xs,m),.ok (ys,n) =>
    if calls : xs ≠ [] then
      if ok : xs = ys ∧ m = status ∧ n = status then
        return ⟨a,xs,calls,ok.2.1 ▸ l,by rw [r,ok.1,ok.2.2]⟩
      throw "different call trace or exit status"
    throw "expected an executed imported call"

end LinkReference.Dynamic.Compare.Exit
