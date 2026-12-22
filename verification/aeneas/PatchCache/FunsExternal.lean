module
public import PatchCache.Types
@[expose] public section
open Aeneas Aeneas.Std Result

-- Each entry in both hash arrays is a Rust u64.
open Classical in
noncomputable def core.mem.size_of (T : Type) : Result Std.Usize :=
  if T = Std.U64 then ok 8#usize else fail .panic
