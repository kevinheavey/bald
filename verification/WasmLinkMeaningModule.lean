import WasmLinkMeaningField
import WasmLinkTablesCustom

/-! What a finished module is to the engine that runs it and to the loader that places it.
`WasmLinkMeaningStart` has what its own code does before the program runs. -/
namespace WasmLink.Meaning
open CoreLink

deriving instance Hashable for ValType, FuncType, Limits, TableType, GlobalType

/-- What an import supplies, with function types spelled out. -/
inductive Shape where
  | func (type : FuncType)
  | table (type : TableType)
  | memory (limits : Limits)
  | global (type : GlobalType)
  | tag (type : FuncType)
  deriving DecidableEq, Hashable, Repr, Inhabited

def isFunc : External → Bool | .func _ => true | _ => false
def isTable : External → Bool | .table _ => true | _ => false
def isMemory : External → Bool | .memory _ => true | _ => false
def isGlobal : External → Bool | .global _ => true | _ => false
def isTag : External → Bool | .tag _ => true | _ => false

def importsOf (m : Module) (test : External → Bool) : Array Import := m.imports.filter (test ·.item)

/-- Item `i` of an index space whose first items are imports. -/
def defined? (m : Module) (test : External → Bool) (items : Array α) (i : Nat) : Option α :=
  let n := (importsOf m test).size
  if i < n then none else items[i-n]?

/-- A function type. One that mentions other types by number would mean
something else in another module, so it is not supported. -/
def typeAt (m : Module) (i : Nat) : Option FuncType :=
  m.types[i]?.filter fun t => (t.params ++ t.results).all fun
    | .ref _ heap => heap < 0
    | _ => true

def shape? (m : Module) : External → Option Shape
  | .func t => (typeAt m t).map .func
  | .table t => some (.table t)
  | .memory l => some (.memory l)
  | .global g => some (.global g)
  | .tag t => (typeAt m t).map .tag

/-- The value of an `i32.const` or `i64.const` expression. -/
def constant? (e : Expr) : Option Nat :=
  match e.toList with
  | 0x41 :: rest => match (Format.mk .sleb 32).read rest with
    | some (v, [0x0b]) => some v
    | _ => none
  | 0x42 :: rest => match (Format.mk .sleb 64).read rest with
    | some (v, [0x0b]) => some v
    | _ => none
  | _ => none

/-- Whether an expression means the same in every module, because it mentions nothing that a module numbers. -/
def portable (e : Expr) : Bool :=
  match Tables.constants.block.get e with
  | .ok is => is.all fun
    | .global _ | .refFunc _ => false
    -- Types of the module have numbers from 0. The others are negative.
    | .refNull heap => heap < 0
    | _ => true
  | .error _ => false

/-- Two modules start a global with the same value. An integer can be spelled in several ways. -/
def SameStart (e e' : Expr) : Prop :=
  (constant? e).isSome = true ∧ constant? e' = constant? e ∨ portable e = true ∧ e' = e

instance (e e' : Expr) : Decidable (SameStart e e') := inferInstanceAs (Decidable (_ ∨ _))

/-- The function that a `ref.func` expression names. -/
def funcRef? (e : Expr) : Option Nat :=
  match e.toList with
  | 0xd2 :: rest => match uleb 5 rest with
    | some (v, [0x0b]) => some v
    | _ => none
  | _ => none

def memory? (m : Module) : Option Limits :=
  match (m.imports.toList.filterMap fun i => match i.item with
      | .memory l => some l
      | _ => none) ++ m.memories.toList with
  | [l] => some l
  | _ => none

/-- Whether addresses in the module's memory have 64 bits. -/
def wideMemory (m : Module) : Bool := (memory? m).any (·.wide)

def sharedMemory (m : Module) : Bool := (memory? m).any (·.shared)

/-- The type of an address in the module's memory. -/
def pointerType (m : Module) : ValType := if wideMemory m then .i64 else .i32

/-- The width of an address. -/
def addressBits (m : Module) : Nat := if wideMemory m then 64 else 32

/-- The few instructions that linkers use in functions of their own. Atomic
ones work on aligned 32-bit words of memory 0, without an offset. -/
inductive Op where
  | call (index : Nat)
  | localGet (index : Nat)
  | localSet (index : Nat)
  /-- Set a local and keep the value on the stack. -/
  | localTee (index : Nat)
  | drop | unreachable
  | block | «end»
  | br (depth : Nat)
  /-- Leave a block chosen by a number, or by `last` if it is too large. -/
  | brTable (depths : List Nat) (last : Nat)
  | globalGet (index : Nat)
  | globalSet (index : Nat)
  /-- Constants, sums and stored numbers have 64 bits if `wide`, and 32 if not. -/
  | const (wide : Bool) (value : Nat)
  | add (wide : Bool)
  | store (wide : Bool) (offset : Nat)
  /-- `memory.init`, `memory.fill` and `data.drop`. -/
  | copy (segment : Nat)
  | fill
  | dropData (segment : Nat)
  /-- `i32.atomic.rmw.cmpxchg`, `i32.atomic.store`, `memory.atomic.wait32` and `.notify`. -/
  | exchange | mark | wait | notify
  deriving DecidableEq, Repr

/-- `n` LEB128 numbers. -/
def ulebs : Nat → Bytes → Option (List Nat × Bytes)
  | 0, rest => some ([], rest)
  | n+1, b => do
    let (v, b) ← uleb 5 b
    let (vs, b) ← ulebs n b
    return (v :: vs, b)

/-- The address offset of a store. The number before it is only a hint about alignment, unless it names a memory. -/
def memoryOffset (code : Bytes) : Option (Nat × Bytes) :=
  (uleb 5 code).bind fun (align, rest) => if align < 64 then uleb 10 rest else none

/-- Read an instruction. -/
def op? : Bytes → Option (Op × Bytes)
  | 0x00 :: b => some (.unreachable, b)
  | 0x02 :: 0x40 :: b => some (.block, b)
  | 0x0b :: b => some (.«end», b)
  | 0x0c :: b => (uleb 5 b).map fun (n, b) => (.br n, b)
  | 0x0e :: b => do
    let (n, b) ← uleb 5 b
    let (depths, b) ← ulebs n b
    let (last, b) ← uleb 5 b
    return (.brTable depths last, b)
  | 0x10 :: b => (uleb 5 b).map fun (n, b) => (.call n, b)
  | 0x1a :: b => some (.drop, b)
  | 0x20 :: b => (uleb 5 b).map fun (n, b) => (.localGet n, b)
  | 0x21 :: b => (uleb 5 b).map fun (n, b) => (.localSet n, b)
  | 0x22 :: b => (uleb 5 b).map fun (n, b) => (.localTee n, b)
  | 0x23 :: b => (uleb 5 b).map fun (n, b) => (.globalGet n, b)
  | 0x24 :: b => (uleb 5 b).map fun (n, b) => (.globalSet n, b)
  | 0x36 :: b => (memoryOffset b).map fun (n, b) => (.store false n, b)
  | 0x37 :: b => (memoryOffset b).map fun (n, b) => (.store true n, b)
  | 0x41 :: b => ((Format.mk .sleb 32).read b).map fun (n, b) => (.const false n, b)
  | 0x42 :: b => ((Format.mk .sleb 64).read b).map fun (n, b) => (.const true n, b)
  | 0x6a :: b => some (.add false, b)
  | 0x7c :: b => some (.add true, b)
  | 0xfc :: 8 :: b => (uleb 5 b).bind fun (n, b) => match b with
    | 0 :: b => some (.copy n, b)
    | _ => none
  | 0xfc :: 9 :: b => (uleb 5 b).map fun (n, b) => (.dropData n, b)
  | 0xfc :: 11 :: 0 :: b => some (.fill, b)
  | 0xfe :: 0x00 :: 2 :: 0 :: b => some (.notify, b)
  | 0xfe :: 0x01 :: 2 :: 0 :: b => some (.wait, b)
  | 0xfe :: 0x17 :: 2 :: 0 :: b => some (.mark, b)
  | 0xfe :: 0x48 :: 2 :: 0 :: b => some (.exchange, b)
  | _ => none

/-- The instructions before the final `end`, without those that do nothing: `nop`, and the
`i32.const 0` and `drop` with which Bald starts the room after a function's code. -/
def instructions? (code : Bytes) : Option (List Op) := go code.length code []
where
  go : Nat → Bytes → List Op → Option (List Op)
    | _, [0x0b], done => some done.reverse
    | n+1, 0x01 :: rest, done | n+1, 0x41 :: 0x80 :: 0x00 :: 0x1a :: rest, done => go n rest done
    | n+1, b, done => (op? b).bind fun (op, rest) => go n rest (op :: done)
    | _, _, _ => none

/-- The code of a function without locals. -/
def ops? (body : Bytes) : Option (List Op) :=
  match body with
  | 0 :: code => instructions? code
  | _ => none

/-- Function `i` as the type and code that an engine runs. -/
def functionAt (m : Module) (i : Nat) : Option (FuncType × Bytes) := do
  let f ← defined? m isFunc m.functions i
  let t ← typeAt m f.type
  return (t, f.body.toList)

/-! ## Addresses

A module can leave its place in memory and in the table to a loader. The loader gives the
start of the module's part of each in two globals, and other modules' addresses in more. The
module's start function and `__wasm_apply_data_relocs` compute its own addresses from these. -/

/-- What an address counts from. -/
inductive Base where
  | fixed
  /-- The start of the module's data, which `__memory_base` holds. -/
  | memory
  /-- The start of its table entries, which `__table_base` holds. -/
  | table
  /-- What the loader puts in an imported global. -/
  | given (global : Nat)
  /-- The argument of `__wasm_init_tls`, which is where a thread wants its own data. -/
  | argument
  deriving DecidableEq, Hashable, Repr, Inhabited

structure Address where
  base : Base
  offset : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- An address of `bits` bits. Arithmetic on addresses wraps. -/
def Address.from (bits : Nat) (base : Base) (offset : Int) : Address := ⟨base, (offset % 2^bits).toNat⟩

/-- Imported global `i`, before the loader has done more than instantiate the module. -/
def importedGlobal? (m : Module) (i : Nat) : Option Address :=
  (importsOf m isGlobal)[i]?.map fun g =>
    if g.module = "env" ∧ g.name = "__memory_base" then ⟨.memory, 0⟩
    else if g.module = "env" ∧ g.name = "__table_base" then ⟨.table, 0⟩
    else ⟨.given i, 0⟩

/-- Whether a loader chooses where the module's data goes. -/
def isMovable (m : Module) : Bool :=
  (importsOf m isGlobal).any fun g => g.module = "env" ∧ g.name = "__memory_base"

/-- The module's own memory is at this base. -/
def homeBase (m : Module) : Base := if isMovable m then .memory else .fixed

/-- What a function without a result does: the globals that it sets, the
numbers that it stores in the module's memory, with their size in bytes, and the ranges
of memory that it sets to zero, with their sizes. -/
structure Effects where
  globals : Std.HashMap Nat Address := {}
  stores : Std.HashMap Nat (Nat × Address) := {}
  zeros : List (Nat × Nat) := []

/-- Run straight code on symbolic addresses. `look` gives the value of a global. No
address is written twice, and every number is as wide as an address. -/
def runOps (look : Nat → Option Address) (bits : Nat) (home : Base) :
    List Op → List Address → Effects → Option (List Address × Effects)
  | [], stack, e => some (stack, e)
  | .const false 0 :: .const wide size :: .fill :: rest, a :: stack, e =>
    if wide = (bits = 64) ∧ a.base = home then
      runOps look bits home rest stack {e with zeros := (a.offset, size) :: e.zeros}
    else none
  | .const wide v :: rest, stack, e =>
    if wide = (bits = 64) then runOps look bits home rest (.from bits .fixed v :: stack) e else none
  | .globalGet i :: rest, stack, e => match look i with
    | some a => runOps look bits home rest (a :: stack) e
    | none => none
  | .add wide :: rest, b :: a :: stack, e =>
    if wide ≠ (bits = 64) then none
    else if a.base = .fixed then runOps look bits home rest (.from bits b.base (a.offset+b.offset) :: stack) e
    else if b.base = .fixed then runOps look bits home rest (.from bits a.base (a.offset+b.offset) :: stack) e
    else none
  | .globalSet i :: rest, a :: stack, e => runOps look bits home rest stack {e with globals := e.globals.insert i a}
  | .store wide p :: rest, value :: a :: stack, e =>
    if wide = (bits = 64) ∧ a.base = home ∧ e.stores.contains (a.offset+p) = false then
      runOps look bits home rest stack
        {e with stores := e.stores.insert (a.offset+p) (if wide then 8 else 4, value)}
    else none
  | _, _, _ => none

/-- The value of a constant expression. -/
def value? (m : Module) (e : Expr) : Option Address :=
  match constant? e with
  | some v => some ⟨.fixed, v⟩
  | none => do
    let ([a], _) ← runOps (importedGlobal? m) (addressBits m) (homeBase m) (← instructions? e.toList) [] {} | none
    return a

/-- Where a segment goes, counted from the module's base. -/
def origin? (m : Module) (e : Expr) : Option Nat := (value? m e).map (·.offset)

/-! ## Memory and tables -/

/-- The function in entry `i` of a table when the module starts. -/
def entryAt (m : Module) (table i : Nat) : Option Nat :=
  m.elements.toList.reverse.findSome? fun s =>
    match s.placement with
    | .active t e => if t = table then
        (origin? m e).bind fun p => if p ≤ i then s.items[i-p]?.bind funcRef? else none
      else none
    | _ => none

/-- What a loader needs to know, if the module has the section for it. -/
def dylink? (m : Module) : Option Dylink := (Tables.dylink.among "dylink.0" m.customs).toOption.bind id

/-- The alignment, as a power of two, that a loader gives to the module's memory. -/
def memoryAlign (m : Module) : Nat := ((dylink? m).map (·.memoryAlign)).getD 0

/-- Bytes of memory that exist when the module starts, or that a loader reserves for it. -/
def memorySize (m : Module) : Nat :=
  if isMovable m then ((dylink? m).map (·.memorySize)).getD 0 else
  match memory? m with
  | some l => l.min*2^(l.page.getD 16)
  | none => 0

end WasmLink.Meaning
