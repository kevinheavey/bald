import WasmLinkMeaningModule

/-! What the start function does if threads share the memory: it has to
initialize memory once, whichever thread comes first. `WasmLinkMeaningThreadsProofs` proves
that running the code does what `boot?` reads in it.

Code without branches is followed without running it, on addresses that may count from
an unknown base. -/
namespace WasmLink.Meaning
open CoreLink

/-! ## Straight code -/

/-- `size` bytes stored at one place: `bytes`, then zeros. -/
structure Store where
  start : Address
  size : Nat
  bytes : ByteArray
  deriving Inhabited

/-- What code has done so far. The last comes first in each list. -/
structure Work where
  stack : List Address := []
  locals : List (Nat × Address) := []
  stores : List Store := []
  /-- Addresses that it stored after all those, each apart from the others: where, and what. -/
  fields : List (Address × Address) := []
  sets : List (Nat × Address) := []
  drops : List Nat := []
  deriving Inhabited

/-- What code can rely on: the value of globals that it has not set, and how much it may write from the bases that it
may write to. -/
structure Frame where
  look : Nat → Option Address
  room : Base → Option Nat

/-- Whether code may write `size` bytes at an address. -/
def Frame.fits (frame : Frame) (a : Address) (size : Nat) : Bool := (frame.room a.base).any (a.offset+size ≤ ·)

/-- Bytes in an address. -/
def addressSize (m : Module) : Nat := if wideMemory m then 8 else 4

/-- The effect of one instruction. An
instruction that could trap or that reads an unknown value has none, nor has arithmetic
on numbers that are not as wide as an address. -/
def Work.step (m : Module) (frame : Frame) (e : Work) : Op → Option Work
  | .const false n => some {e with stack := ⟨.fixed, n%2^32⟩ :: e.stack}
  | .const true n => if wideMemory m then some {e with stack := ⟨.fixed, n%2^64⟩ :: e.stack} else none
  | .localGet i => (e.locals.lookup i).map fun v => {e with stack := v :: e.stack}
  | .localSet i => match e.stack with
    | v :: stack => some {e with stack, locals := (i, v) :: e.locals}
    | _ => none
  | .localTee i => match e.stack with
    | v :: stack => some {e with stack := v :: stack, locals := (i, v) :: e.locals}
    | _ => none
  | .globalGet g => match e.sets.lookup g with
    | some v => some {e with stack := v :: e.stack}
    | none => (frame.look g).map fun v => {e with stack := ⟨v.base, v.offset%2^addressBits m⟩ :: e.stack}
  | .globalSet g => match e.stack with
    | v :: stack => some {e with stack, sets := (g, v) :: e.sets}
    | _ => none
  | .add wide => match e.stack with
    | b :: a :: stack =>
      if wide ≠ wideMemory m then none
      else if b.base = .fixed then some {e with stack := ⟨a.base, (a.offset+b.offset)%2^addressBits m⟩ :: stack}
      else if a.base = .fixed then some {e with stack := ⟨b.base, (a.offset+b.offset)%2^addressBits m⟩ :: stack}
      else none
    | _ => none
  | .copy s => match e.stack, m.data[s]? with
    | ⟨.fixed, size⟩ :: ⟨.fixed, 0⟩ :: a :: stack, some ⟨.passive, bytes⟩ =>
      if e.fields = [] ∧ size ≤ bytes.size ∧ frame.fits a size ∧ !e.drops.contains s then
        some {e with stack, stores := ⟨a, size, bytes⟩ :: e.stores} else none
    | _, _ => none
  | .fill => match e.stack with
    | ⟨.fixed, size⟩ :: ⟨.fixed, 0⟩ :: a :: stack =>
      if e.fields = [] ∧ frame.fits a size then
        some {e with stack, stores := ⟨a, size, .empty⟩ :: e.stores} else none
    | _ => none
  | .store wide offset => match e.stack with
    | v :: a :: stack =>
      if wide = wideMemory m ∧ frame.fits ⟨a.base, a.offset+offset⟩ (addressSize m) ∧ e.fields.all (fun f => f.1.base = a.base ∧
          (f.1.offset+addressSize m ≤ a.offset+offset ∨ a.offset+offset+addressSize m ≤ f.1.offset)) then
        some {e with stack, fields := (⟨a.base, a.offset+offset⟩, v) :: e.fields} else none
    | _ => none
  | .dropData s => if s < m.data.size then some {e with drops := s :: e.drops} else none
  | _ => none

/-- The effect of code that leaves nothing on the stack. -/
def Work.run (m : Module) (frame : Frame) (code : List Op) (e : Work) : Option Work :=
  (code.foldlM (fun e op => Work.step m frame e op) e).bind fun e => if e.stack.isEmpty then some e else none

/-- Code that may use one kind of local. `Work` never reads one that is not set, so what they are does not matter. -/
def code? (body : Bytes) : Option (List Op) :=
  match body with
  | 1 :: rest => do
    let (_, _ :: code) ← uleb 5 rest | none
    instructions? code
  | _ => ops? body

def usesLocals (code : List Op) : Bool :=
  code.any fun | .localGet _ | .localSet _ | .localTee _ => true | _ => false

/-- The code of a function, with that of any function that it calls in the place of the call. Only one of them may
have locals, as each has its own. -/
def inlined? (m : Module) (body : Bytes) : Option (List Op) := do
  let code ← code? body
  let called ← (code.filterMap fun | .call n => some n | _ => none).mapM fun n => do
    let (type, body) ← functionAt m n
    if type ≠ ⟨[], []⟩ then none else return (n, ← code? body)
  if ((code :: called.map (·.2)).filter usesLocals).length ≤ 1 then
    return code.flatMap fun | .call n => (called.lookup n).getD [] | op => [op]
  else none

/-! ## Once only -/

/-- Code that does `first` in only one of the threads that share a memory. The word whose address
`flag` puts on the stack is 0 at first, 1 while a thread works on `first`, and 2 from then
on. The others wait for that, then all do `always`. -/
def once (flag : Op) (first always : List Op) : List Op :=
  [.block, .block, .block, flag, .const false 0, .const false 1, .exchange, .brTable [0, 1] 2, .«end»] ++ first ++
  [flag, .const false 2, .mark, flag, .const false (2^32-1), .notify, .drop, .br 1, .«end»,
   flag, .const false 1, .const true (2^64-1), .wait, .drop, .«end»] ++ always

/-- What the start function does. -/
structure Boot where
  /-- The word that keeps all but one thread from initializing memory. Without one, every
  instance does so. -/
  flag : Option Address := none
  /-- What it does in the first instance. -/
  first : Work := {}
  /-- What it does in the others. If there is a flag, that touches no memory. -/
  others : Work := {}
  deriving Inhabited

/-- What start-up code can rely on. It may write to the module's part of memory. Of the globals, the loader has set only
the module's own bases. -/
def bootFrame (m : Module) : Frame where
  look i := (importedGlobal? m i).filter fun a => a.base = .memory ∨ a.base = .table
  room base := if base = homeBase m then some (memorySize m) else none

/-- Code that `once` may have made: what comes before it, and its arguments. -/
def parts? (code : List Op) : Option (List Op × Op × List Op × List Op) := do
  let before := code.takeWhile (· != .block)
  let .block :: .block :: .block :: flag :: rest := code.drop before.length | none
  let first := (rest.drop 5).takeWhile (· != .mark)
  let first := first.take (first.length-2)
  let always := rest.drop (first.length+20)
  if code = before ++ once flag first always then some (before, flag, first, always) else none

/-- The address that an instruction puts on the stack. -/
def Work.names? (m : Module) (e : Work) (flag : Op) : Option Address :=
  match flag with
  | .const _ _ | .localGet _ => match e.stack, Work.step m (bootFrame m) e flag with
    | [], some e => e.stack.head?
    | _, _ => none
  | _ => none

/-- What the start function does, or nothing if it is of another form. -/
def boot? (m : Module) : Option Boot := do
  let some start := m.start | return {}
  let (type, body) ← functionAt m start
  let code ← inlined? m body
  if type ≠ ⟨[], []⟩ then none
  let run := Work.run m (bootFrame m)
  match parts? code with
  | some (before, name, first, always) =>
    let before ← run before {}
    let flag ← before.names? m name
    let others ← run always before
    let filled ← run first before
    let first ← run always filled
    if filled.names? m name = some flag ∧ others.stores.isEmpty ∧ first.fields.isEmpty ∧ others.fields.isEmpty ∧
        flag.base = homeBase m ∧ flag.offset%4 = 0 ∧ (isMovable m = true → 2 ≤ memoryAlign m) ∧ flag.offset+4 ≤ memorySize m ∧
        first.stores.all (fun s => s.start.offset+s.size ≤ flag.offset ∨ flag.offset+4 ≤ s.start.offset) then
      some ⟨some flag, first, others⟩ else none
  | none =>
    let e ← run code {}
    if e.fields.isEmpty then some ⟨none, e, e⟩ else none

end WasmLink.Meaning
