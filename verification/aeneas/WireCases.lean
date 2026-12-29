import Wire

/-! Observe the complete emitted bytes. Every counterexample goes through
the extracted Rust and an actual vector with a nonempty prefix for fields. -/
open Aeneas Aeneas.Std Result wire wire.bald_wasm_memory_policy

private def seed : alloc.vec.Vec Std.U8 :=
  alloc.slice.Slice.into_vec (Std.Array.make 1#usize [90#u8]).to_slice

private def bytes (action : Result (alloc.vec.Vec Std.U8)) : Option (List Nat) :=
  match action.match with
  | .ok output => some (output.val.map UScalar.val)
  | _ => none

def wordBytes (value : Std.U64) := bytes (bald_binary_write.write_uleb128 seed value)

def memoryBytes (n : Std.U64) (g : Growth) (p : PageSize) (wide : Bool) :=
  bytes (memory_type seed ⟨n,g,p,wide⟩)

def UlebPair := wordBytes 16384#u64
def UlebFinal := wordBytes 128#u64
def MemoryFlags := memoryBytes 1#u64 (.Shared 2#u64) .Standard false
def MemoryMaximum := memoryBytes 1#u64 (.Bounded 128#u64) .Standard true
def MemoryExponent := memoryBytes 3#u64 .Unbounded .Byte false
