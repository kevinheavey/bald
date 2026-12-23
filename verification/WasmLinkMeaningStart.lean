import WasmLinkMeaningThreads

/-! What memory and globals hold when the program in a module starts to run. -/
namespace WasmLink.Meaning
open CoreLink

/-- What the start function does. It runs before the loader knows where other modules are, so
it can only use the module's own bases. With shared memory, `boot?` has the details, and this
has the globals that are the same in every thread. -/
def startEffects? (m : Module) : Option Effects :=
  if sharedMemory m then (boot? m).map fun b => {globals := .ofList b.others.sets.reverse} else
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

/-! ## Memory -/

/-- Bytes with a place in memory. After the end of `bytes` come zeros. -/
structure Write where
  start : Nat
  size : Nat
  bytes : ByteArray
  deriving Inhabited

def Write.byte? (w : Write) (a : Nat) : Option UInt8 :=
  if w.start ≤ a ∧ a-w.start < w.size then some ((w.bytes.data[a-w.start]?).getD 0) else none

def Store.write (s : Store) : Write := ⟨s.start.offset, s.size, s.bytes⟩

/-- What active segments write. The last comes first. -/
def actives (m : Module) : List Write :=
  m.data.toList.reverse.filterMap fun d => match d.placement with
    | .active 0 e => (origin? m e).map (⟨·, d.bytes.size, d.bytes⟩)
    | _ => none

/-- What fills memory before any export can run: active segments,
then the start function. The last write comes first. -/
def writes (m : Module) : List Write :=
  (if sharedMemory m then ((boot? m).map (·.first.stores.map Store.write)).getD []
    else ((startEffects? m).map (·.zeros.map fun (a, size) => ⟨a, size, .empty⟩)).getD []) ++ actives m

/-- The byte at an address before any export runs. Memory is zero where nothing writes. The address
counts from the start of the module's memory if a loader places it. -/
def byteAt (m : Module) (a : Nat) : UInt8 := ((writes m).findSome? (·.byte? a)).getD 0

/-- The value of a global before any export runs, in the thread that initializes shared memory. -/
def firstValue? (m : Module) (n : Nat) : Option Address :=
  (boot? m).bind (·.first.sets.lookup n) <|>
    (defined? m isGlobal m.globals n).bind fun g => (constant? g.init).map (⟨.fixed, ·⟩)

end WasmLink.Meaning
