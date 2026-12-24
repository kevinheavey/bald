import ResolveShards

/-! The second global name of a file whose global symbols start at 3. It has a key. -/
open Aeneas Aeneas.Std Result bald_resolve_shards
namespace FirstPassCases

instance : Foreign Unit where
  type0 := Unit
  function0 _ _ _ := ok ()

/-- The key of every name is 5. -/
def keys : core.ops.function.Fn Unit ((Option Std.Usize) × (Std.U64 × Std.U64 × Std.Usize)) Std.U32 where
  FnMutInst := ⟨⟨fun _ _ => ok 5#u32⟩,fun s _ => ok (5#u32,s)⟩
  call _ _ := ok 5#u32

/-- The symbol, the shard and the slot. -/
def FirstPass : Option (Nat × Nat × Nat) :=
  match (do
    let rows : FileRows (σ := Unit) Unit := ⟨Slice.from [⟨1#u32,0#u32,1#u64,7#u64⟩,⟨1#u32,0#u32,18#u64,8#u64⟩] (by scalar_tac),none,3#usize,()⟩
    let (row,_) ← FileRows.Insts.Bald_resolve_namesScatterRowsOcc.next keys rows 1#usize
    ok row : Result (bald_resolve_names.scatter.Row bald_resolve_occ.Occ)).match with
  | .ok row => some (row.entry.sym.val,row.shard.val,row.slot.val)
  | _ => none

end FirstPassCases
