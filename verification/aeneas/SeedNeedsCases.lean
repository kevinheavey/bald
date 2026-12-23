import ResolveExtractWorklist

/-! Ordinary references, hidden ones and tentative definitions, for each
strongest definition of the name. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_worklist
namespace SeedNeedsCases

def words {T : Type} (l : List T) (h : l.length ≤ Usize.max) : alloc.vec.Vec T := alloc.vec.Vec.from l h

def pair (b : Std.U8) : bald_resolve_lazy_buffers.StatePair := ⟨(b,id),(0#u8,id)⟩

/-- Four names: undefined, weak, tentative and strong. -/
def table : bald_resolve_lazy_table.LazyTable where
  default_guards := ⟨[]⟩
  default_plain := ⟨[]⟩
  plain_versions := ⟨[]⟩
  queries := none
  slots := ⟨words [pair 0#u8,pair 1#u8,pair 2#u8,pair 3#u8] (by scalar_tac),words [] (by scalar_tac)⟩
  shards := words [] (by scalar_tac)
  key_ranges := none
  shard_mask := 0#usize
  bloom := words [] (by scalar_tac)
  providers := ⟨[]⟩
  later_definers := none
  order := ⟨words [] (by scalar_tac),none,words [] (by scalar_tac),words [] (by scalar_tac),false,false,false,false⟩

def entry (n : Std.Usize) (up hidden : Bool) (h : n.val ≠ 0 := by scalar_tac) : bald_resolve_extract_queue.QueueEntry :=
  { entry := ⟨⟨⟨n,by scalar_tac⟩⟩,()⟩, member := none, fallback := ⟨⟨1#u32,by scalar_tac⟩⟩, upgrade_common := up,
    after_provider := false, in_group := false, «local» := hidden, early := false, blocked := false,
    expression := false, late_expression := false }

def kept (up hidden : Bool) : List (Option Bool) :=
  [entry 4#usize up hidden,entry 8#usize up hidden,entry 12#usize up hidden,entry 16#usize up hidden].map fun e =>
    match (keeps_seed table e).match with
    | .ok b => some b
    | _ => none

def SeedPlain := kept false false
def SeedUpgrade := kept true false
def SeedHidden := kept false true

/-- An ordinary reference, one after its provider's archive, one from a script and a blocked one. -/
def dropped (after script blocked : Bool) : List (Option Bool) :=
  [4#usize,8#usize,16#usize].attach.map fun ⟨n,h⟩ =>
    match (bald_resolve_extract_queue.QueueEntry.settled
        {entry n false false (by simp at h; rcases h with h | h | h <;> subst h <;> scalar_tac) with
          after_provider := after, expression := script, blocked := blocked} table).match with
    | .ok b => some b
    | _ => none

def LateAfter := [dropped false false false,dropped true false false]
def LateScript := dropped false true false

end SeedNeedsCases
