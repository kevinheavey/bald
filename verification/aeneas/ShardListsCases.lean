import ResolveShardState

/-! The lists of two shards, where only the first one saw a COMMON symbol. -/
open Aeneas Aeneas.Std Result bald_resolve_shard_state
namespace ShardListsCases

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit

def shard (common : Bool) (undefined tls : List Std.U32) (h : undefined.length ≤ 2 ∧ tls.length ≤ 2) : ShardOut (σ := Unit) :=
  ⟨[],alloc.vec.Vec.new _,common,alloc.vec.Vec.new _,.from undefined (by scalar_tac),.from tls (by scalar_tac),()⟩

def lists : Option ShardLists :=
  match (ShardLists.gather (σ := Unit) (Slice.from [shard true [1#u32] [4#u32] (by simp),
      shard false [2#u32,3#u32] [] (by simp)] (by scalar_tac))).match with
  | .ok lists => some lists
  | _ => none

/-- The undefined names of both, in shard order. -/
def GatheredLists : Option (List Nat) := lists.map fun l => l.undefined.val.map (·.val)
def SeenCommon : Option Bool := lists.map (·.has_common)

def global (rank : Std.U8) : bald_resolve_types.Global (σ := Unit) :=
  ⟨(),0#u32,.WeakUndef,rank,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

/-- The names of a shard that nothing defines. Its first global has number 7. -/
def OpenGlobals : Option (List Nat) :=
  match (undefined_globals (σ := Unit) (Slice.from [global 0#u8,global 3#u8,global 0#u8] (by scalar_tac)) 7#u32).match with
  | .ok ids => some (ids.val.map fun c => (show Std.U32 from c).val)
  | _ => none

end ShardListsCases
