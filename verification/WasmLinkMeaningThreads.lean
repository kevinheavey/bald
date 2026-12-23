import WasmLinkMeaningModule

/-! What the start function does if threads share the memory: it has to
initialize memory once, whichever thread comes first. `WasmLinkMeaningThreadsProofs` proves
that running the code does what `boot?` reads in it.

Code without branches is followed without running it. Its only unknown is
the argument, which is where a thread wants its own data. -/
namespace WasmLink.Meaning
open CoreLink


/-- A number, or one that is to be added to the argument. -/
structure Num where
  relative : Bool
  n : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `size` bytes stored at one place: `bytes`, then zeros. -/
structure Store where
  start : Num
  size : Nat
  bytes : ByteArray
  deriving Inhabited

/-- What code has done so far. The last comes first in each list. -/
structure Work where
  stack : List Num := []
  stores : List Store := []
  sets : List (Nat × Num) := []
  drops : List Nat := []
  deriving Inhabited

/-- The effect of one instruction, given the end of the memory that it may write to. An
instruction that could trap or that reads an unknown value has none, nor has arithmetic
on numbers that are not as wide as an address. -/
def Work.step (m : Module) (room : Bool → Nat) (e : Work) : Op → Option Work
  | .const false n => some {e with stack := ⟨false, n%2^32⟩ :: e.stack}
  | .const true n => if wideMemory m then some {e with stack := ⟨false, n%2^64⟩ :: e.stack} else none
  | .localGet 0 => some {e with stack := ⟨true, 0⟩ :: e.stack}
  | .globalGet g => (e.sets.lookup g).map fun v => {e with stack := v :: e.stack}
  | .globalSet g => match e.stack with
    | v :: stack => some {e with stack, sets := (g, v) :: e.sets}
    | _ => none
  | .add false => match e.stack with
    | ⟨false, b⟩ :: ⟨r, a⟩ :: stack => if wideMemory m then none else some {e with stack := ⟨r, (a+b)%2^32⟩ :: stack}
    | _ => none
  | .add true => match e.stack with
    | ⟨false, b⟩ :: ⟨r, a⟩ :: stack => if wideMemory m then some {e with stack := ⟨r, (a+b)%2^64⟩ :: stack} else none
    | _ => none
  | .copy s => match e.stack, m.data[s]? with
    | ⟨false, size⟩ :: ⟨false, 0⟩ :: a :: stack, some ⟨.passive, bytes⟩ =>
      if size ≤ bytes.size ∧ a.n+size ≤ room a.relative ∧ !e.drops.contains s then
        some {e with stack, stores := ⟨a, size, bytes⟩ :: e.stores} else none
    | _, _ => none
  | .fill => match e.stack with
    | ⟨false, size⟩ :: ⟨false, 0⟩ :: a :: stack =>
      if a.n+size ≤ room a.relative then
        some {e with stack, stores := ⟨a, size, .empty⟩ :: e.stores} else none
    | _ => none
  | .dropData s => if s < m.data.size then some {e with drops := s :: e.drops} else none
  | _ => none

/-- The effect of code that leaves nothing on the stack. -/
def Work.run (m : Module) (room : Bool → Nat) (code : List Op) (e : Work) : Option Work :=
  (code.foldlM (fun e op => Work.step m room e op) e).bind fun e => if e.stack.isEmpty then some e else none

/-- Code that does `first` in only one of the threads that share a memory. The word at
`flag` is 0 at first, 1 while a thread works on `first`, and 2 from then
on. The others wait for that, then all do `always`. -/
def once (wide : Bool) (flag : Nat) (first always : List Op) : List Op :=
  [.block, .block, .block, .const wide flag, .const false 0, .const false 1, .exchange, .brTable [0, 1] 2, .«end»] ++ first ++
  [.const wide flag, .const false 2, .mark, .const wide flag, .const false (2^32-1), .notify, .drop, .br 1, .«end»,
   .const wide flag, .const false 1, .const true (2^64-1), .wait, .drop, .«end»] ++ always

/-- What the start function does. -/
structure Boot where
  /-- The word that keeps all but one thread from initializing memory. Without one, every
  instance does so. -/
  flag : Option Nat := none
  /-- What it does in the first instance. -/
  first : Work := {}
  /-- What it does in the others. That touches no memory and no global. -/
  others : Work := {}
  deriving Inhabited

/-- How far start-up code may write. It has no argument. -/
def bootRoom (m : Module) (relative : Bool) : Nat := if relative then 0 else memorySize m

/-- The parts of code that `once` may have made. -/
def parts? (wide : Bool) (code : List Op) : Option (Nat × List Op × List Op) := do
  let .block :: .block :: .block :: start :: rest := code | none
  let .const _ flag := start | none
  let first := (rest.drop 5).takeWhile (· != .mark)
  let first := first.take (first.length-2)
  let always := rest.drop (first.length+20)
  if code = once wide flag first always then some (flag, first, always) else none

/-- What the start function does, or nothing if it is of another form. -/
def boot? (m : Module) : Option Boot := do
  let some start := m.start | return {}
  let (type, body) ← functionAt m start
  let code ← ops? body
  if type ≠ ⟨[], []⟩ then none
  match parts? (wideMemory m) code with
  | some (flag, first, always) =>
    let others ← Work.run m (bootRoom m) always {}
    let first ← (Work.run m (bootRoom m) first {}).bind (Work.run m (bootRoom m) always)
    if others.stores.isEmpty ∧ others.sets.isEmpty ∧ flag%4 = 0 ∧ flag < 2^addressBits m ∧ flag+4 ≤ memorySize m ∧
        first.stores.all (fun s => s.start.n+s.size ≤ flag ∨ flag+4 ≤ s.start.n) then
      some ⟨some flag, first, others⟩ else none
  | none => return ⟨none, ← Work.run m (bootRoom m) code {}, {}⟩

end WasmLink.Meaning
