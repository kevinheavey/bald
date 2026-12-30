import PeDeal

/-! Three import descriptors, the first of which goes last. -/
open Aeneas Aeneas.Std Result bald_pe_gnu_import_order PartialLoop
namespace DealExample

def things : alloc.vec.Vec (Std.U32 × Nat) := ⟨.from [(9#u32,7),(1#u32,8),(4#u32,5)] (by simp; scalar_tac)⟩
def places : alloc.vec.Vec Std.U64 := ⟨.from [40#u64,0#u64,20#u64] (by simp; scalar_tac)⟩

theorem dealt : Gives (deal core.cmp.OrdU32 things places) fun r => (r.val.map (·.1)).Perm [7,8,5] ∧ (r.val.map (·.2)).Perm [40#u64,0#u64,20#u64] :=
  PeDeal.deal_ok core.cmp.OrdU32 (compareOn (·.val)) (fun _ _ => rfl) things places rfl

#print axioms dealt
end DealExample
