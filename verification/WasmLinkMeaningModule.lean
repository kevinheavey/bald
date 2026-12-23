import WasmLinkMeaningField
import WasmLinkTablesCustom

/-! What a finished module is to the engine that runs it and to the loader that places it. -/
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

/-- The type of an address in the module's memory. -/
def pointerType (m : Module) : ValType :=
  if (memory? m).any (·.wide) then .i64 else .i32

/-- The few instructions that linkers use in functions of their own. -/
inductive Op where
  | call (index : Nat)
  | localGet (index : Nat)
  | drop | unreachable
  | globalGet (index : Nat)
  | globalSet (index : Nat)
  /-- A constant, sum or stored number is as wide as an address. -/
  | const (wide : Bool) (value : Int)
  | add (wide : Bool)
  | store (wide : Bool) (offset : Nat)
  /-- Set a range of memory to one byte. -/
  | fill
  deriving DecidableEq, Repr

/-- The instructions before the final `end`. -/
def instructions? (code : Bytes) : Option (List Op) := go code.length code []
where
  go : Nat → Bytes → List Op → Option (List Op)
    | _, [0x0b], done => some done.reverse
    | n+1, 0x01 :: rest, done => go n rest done
    | n+1, 0x00 :: rest, done => go n rest (.unreachable :: done)
    | n+1, 0x1a :: rest, done => go n rest (.drop :: done)
    | n+1, 0x6a :: rest, done => go n rest (.add false :: done)
    | n+1, 0x7c :: rest, done => go n rest (.add true :: done)
    | n+1, 0x10 :: rest, done => (uleb 5 rest).bind fun (i, rest) => go n rest (.call i :: done)
    | n+1, 0x20 :: rest, done => (uleb 5 rest).bind fun (i, rest) => go n rest (.localGet i :: done)
    | n+1, 0x23 :: rest, done => (uleb 5 rest).bind fun (i, rest) => go n rest (.globalGet i :: done)
    | n+1, 0x24 :: rest, done => (uleb 5 rest).bind fun (i, rest) => go n rest (.globalSet i :: done)
    | n+1, 0x41 :: rest, done => (sleb 5 rest).bind fun (v, rest) => go n rest (.const false v :: done)
    | n+1, 0x42 :: rest, done => (sleb 10 rest).bind fun (v, rest) => go n rest (.const true v :: done)
    -- The number after the opcode is only a hint about alignment, unless it names a memory.
    | n+1, 0x36 :: rest, done => (memoryOffset rest).bind fun (p, rest) => go n rest (.store false p :: done)
    | n+1, 0x37 :: rest, done => (memoryOffset rest).bind fun (p, rest) => go n rest (.store true p :: done)
    | n+1, 0xfc :: 0x0b :: 0x00 :: rest, done => go n rest (.fill :: done)
    | _, _, _ => none
  memoryOffset (code : Bytes) : Option (Nat × Bytes) :=
    (uleb 5 code).bind fun (align, rest) => if align < 64 then uleb 10 rest else none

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
  deriving DecidableEq, Hashable, Repr, Inhabited

structure Address where
  base : Base
  offset : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- An address of `bits` bits. Arithmetic on addresses wraps. -/
def Address.from (bits : Nat) (base : Base) (offset : Int) : Address := ⟨base, (offset % 2^bits).toNat⟩

def addressBits (m : Module) : Nat := if (memory? m).any (·.wide) then 64 else 32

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
    if wide = (bits = 64) ∧ a.base = home ∧ 0 ≤ size then
      runOps look bits home rest stack {e with zeros := (a.offset, size.toNat) :: e.zeros}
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

/-- What the start function does. It runs before the loader knows where other modules are, so
it can only use the module's own bases. -/
def startEffects? (m : Module) : Option Effects :=
  match m.start with
  | none => some {}
  | some n => do
    let look (i : Nat) := (importedGlobal? m i).filter fun a => a.base = .memory ∨ a.base = .table
    let code (n : Nat) := (functionAt m n).bind fun (_, body) => ops? body
    -- It may call others that do the work.
    let parts ← (← code n).mapM fun
      | .call n => code n
      | op => some [op]
    let (_, e) ← runOps look (addressBits m) (homeBase m) parts.flatten [] {}
    if e.stores.isEmpty then some e else none

/-- The function that a loader calls when all modules are in place. -/
def relocator : String := "__wasm_apply_data_relocs"

/-- The value of a global while the program runs, given what the start function
did. One that can change later has none. -/
def Effects.global? (start : Effects) (m : Module) (n : Nat) : Option Address :=
  match start.globals[n]? with
  | some a => some a
  | none =>
    if n < (importsOf m isGlobal).size then importedGlobal? m n else
    (defined? m isGlobal m.globals n).bind fun g => if g.type.mutable then none else value? m g.init

/-- What the relocator does, given what the start function did. -/
def relocate? (m : Module) (start : Effects) : Option Effects :=
  match m.exports.find? fun e => e.name = relocator ∧ e.space = .func with
  | none => some {}
  | some e => do
    let (type, body) ← functionAt m e.index
    if type ≠ ⟨[], []⟩ then none
    let (_, e) ← runOps (start.global? m) (addressBits m) (homeBase m) (← ops? body) [] {}
    if e.globals.isEmpty ∧ e.zeros.isEmpty then some e else none

/-- What a module does before the program in it runs. -/
structure Startup where
  /-- By the start function. -/
  start : Option Effects
  /-- By the relocator. -/
  loaded : Option Effects

def startup (m : Module) : Startup :=
  let start := startEffects? m
  ⟨start, start.bind (relocate? m)⟩

/-- The address that a global holds while the program runs. -/
def Startup.global? (s : Startup) (m : Module) (n : Nat) : Option Address := s.start.bind (·.global? m n)

/-- The size and value of what the relocator stores at an address. -/
def Startup.stored? (s : Startup) (a : Nat) : Option (Nat × Address) := s.loaded.bind (·.stores[a]?)

/-! ## Memory and tables -/

/-- The byte at an address when the module starts. A later segment
overwrites an earlier one, and the rest of memory is zero. The address counts from
the start of the module's memory if a loader places it, and so does an entry of its table. -/
def byteAt (m : Module) (a : Nat) : UInt8 :=
  (m.data.toList.reverse.findSome? fun d =>
    match d.placement with
    | .active 0 e => (origin? m e).bind fun p => if p ≤ a then d.bytes[a-p]? else none
    | _ => none).getD 0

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
