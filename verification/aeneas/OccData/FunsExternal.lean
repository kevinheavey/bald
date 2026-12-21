module
public import OccData.Types
@[expose] public section

/-! Each occurrence has a single writer. Publication to the next
phase is an explicit premise of this model. Only relaxed accesses
are used within a phase. -/
open Aeneas Aeneas.Std Result
namespace OccData.core.sync.atomic

abbrev Cell := Atomic Std.U64 (private.Align8 Std.U64)

namespace AtomicU64Align8U64.impl

def new (word : Std.U64) : Result Cell := ok ⟨word,fun _ => ok ()⟩

def load (cell : Cell) : Ordering → Result Std.U64
  | .Relaxed => ok cell.value
  | _ => fail .panic

def store (cell : Cell) (word : Std.U64) : Ordering → Result Unit
  | .Relaxed => cell.observe word
  | _ => fail .panic

end AtomicU64Align8U64.impl
end OccData.core.sync.atomic
