import WasmLinkWritten
import WasmLinkMeaningThreads

/-! The code with which a linker's own functions prepare memory and globals, from the
numbers of the link. Bald writes it (`WasmRuntimeCode`). -/
namespace WasmLink.Meaning

/-- Chunk of the initial memory: a segment, or zeros. -/
structure Chunk where
  segment : Option Nat
  address : Nat
  size : Nat
  /-- Each thread has a copy. -/
  local_ : Bool
  deriving Inhabited

/-- An address that start-up code works out, maybe from a global. -/
inductive Computed where
  | absolute (offset : Nat)
  | plus (global offset : Nat)
  /-- A global holds an address of the loader's, and often that is all. -/
  | given (global offset : Nat)

def Computed.ops (wide : Bool) : Computed → List Op
  | .absolute n => [.const wide n]
  | .plus g n => [.globalGet g, .const wide n, .add wide]
  | .given g n => if n = 0 then [.globalGet g] else [.globalGet g, .const wide n, .add wide]

/-- Where the thread-locals are, and what depends on it. -/
structure Block where
  base : Nat
  size : Nat
  /-- The global that holds the address of a thread's block. -/
  global : Nat
  /-- Globals that hold addresses in the block, with their offsets. -/
  pointers : List (Nat × Nat)
  /-- Addresses in the block that a segment cannot hold, with their offsets. -/
  stores : List (Nat × Computed)

/-- Set the globals that hold addresses in the block. -/
def Block.pointerOps (wide : Bool) (b : Block) : List Op :=
  b.pointers.flatMap fun (g, offset) => [.globalGet b.global, .const wide offset, .add wide, .globalSet g]

/-- Store computed addresses, counting from a global if there is one. -/
def storeOps (wide : Bool) (base : Option Nat) (stores : List (Nat × Computed)) : List Op :=
  stores.flatMap fun (offset, value) => .const wide offset :: ((base.map fun g => [.globalGet g, .add wide]).getD [] ++ value.ops wide ++ [.store wide 0])

/-- Whether one segment is all of the block, so that nothing has to be cleared. -/
def Block.covered (b : Block) (pieces : List Chunk) : Bool :=
  match pieces.filter (·.local_) with
  | [p] => p.segment.isSome && p.address == b.base && p.size == b.size
  | _ => false

/-- Copy a segment into the block whose address is in local 0. -/
def Block.templateOps (wide : Bool) (b : Block) (p : Chunk) : List Op :=
  match p.local_, p.segment with
  | true, some s => .localGet 0 :: ((if p.address = b.base then [] else [.const wide (p.address-b.base), .add wide]) ++
      [.const false 0, .const false p.size, .copy s])
  | _, _ => []

/-- What `__wasm_init_tls` does with the address of a new block, its argument. -/
def Block.threadOps (wide : Bool) (b : Block) (pieces : List Chunk) : List Op :=
  (if b.size = 0 then [] else
    [.localGet 0, .globalSet b.global] ++ b.pointerOps wide ++
      (if b.covered pieces then [] else [.localGet 0, .const false 0, .const wide b.size, .fill]) ++
      pieces.flatMap (b.templateOps wide)) ++
  storeOps wide (some b.global) b.stores

/-! ## Shared memory

Only the first thread fills the memory (`once`). -/

/-- Whether addresses have 64 bits, and the global that a loader puts the start of the module's data in, if one does. -/
structure Home where
  wide : Bool
  base : Option Nat

/-- Work out an address in the module's data. -/
def Home.addressOps (h : Home) (a : Nat) : List Op :=
  .const h.wide a :: (h.base.map fun g => [.globalGet g, .add h.wide]).getD []

/-- Whoever has to work out the address of the flag keeps it in a local. -/
def Home.flagOp (h : Home) (flag : Nat) : Op := if h.base.isSome then .localGet 0 else .const h.wide flag

def Home.before (h : Home) (flag : Nat) : List Op :=
  (h.base.map fun g => [.globalGet g, .const h.wide flag, .add h.wide, .localSet 0]).getD []

/-- Whether filling a piece also points the first thread's base at its block. -/
def Block.starts (b : Block) (p : Chunk) : Bool := p.local_ && p.address == b.base

/-- Set the base to the address on the stack, and leave that there. -/
def Block.keepOps (h : Home) (b : Block) : List Op :=
  if h.base.isSome then [.localTee 1, .globalSet b.global, .localGet 1] else [.const h.wide b.base, .globalSet b.global]

/-- Fill one piece of memory. `set` says whether the base is set already. -/
def Block.fillOps (h : Home) (b : Block) (set : Bool) (p : Chunk) : List Op :=
  h.addressOps p.address ++ ((if b.starts p && !set then b.keepOps h else []) ++
    match p.segment with
    | some s => [.const false 0, .const false p.size, .copy s]
    | none => [.const false 0, .const h.wide p.size, .fill])

def Block.fillAll (h : Home) (b : Block) : Bool → List Chunk → List Op
  | _, [] => []
  | set, p :: ps => b.fillOps h set p ++ b.fillAll h (set || b.starts p) ps

/-- What follows if there are thread-locals. -/
def Block.finishOps (h : Home) (b : Block) (set : Bool) : List Op :=
  (if set then [] else h.addressOps b.base ++ [.globalSet b.global]) ++ (b.pointerOps h.wide ++
    if h.base.isSome then [] else storeOps h.wide none (b.stores.map fun (offset, value) => (b.base+offset, value)))

/-- What only the first thread does. -/
def Block.firstOps (h : Home) (b : Block) (pieces : List Chunk) : List Op :=
  b.fillAll h false pieces ++ if pieces.any (·.local_) then b.finishOps h (pieces.any b.starts) else []

/-- Every instance drops the segments that it does not need again. -/
def dropOps (pieces : List Chunk) : List Op :=
  pieces.filterMap fun p => if p.local_ then none else p.segment.map .dropData

/-- What `__wasm_init_memory` does. -/
def Block.startOps (h : Home) (flag : Nat) (b : Block) (pieces : List Chunk) : List Op :=
  h.before flag ++ once (h.flagOp flag) (b.firstOps h pieces) (dropOps pieces)

end WasmLink.Meaning
