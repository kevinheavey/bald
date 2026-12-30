import PeGnuImportOrder

/-! An observation of the sort of import descriptors. -/
open Aeneas Aeneas.Std Result bald_pe_gnu_import_order
namespace DealCases

/-- 7 has the key 3 and 8 the key 1, and there are the places 40 and 20. -/
def MoveDeal : Option (List (Nat × Nat)) :=
  match (deal core.cmp.OrdU32 ⟨.from [(3#u32,7),(1#u32,8)] (by simp; scalar_tac)⟩ ⟨.from [40#u64,20#u64] (by simp; scalar_tac)⟩).match with
  | .ok r => some (r.val.map fun p => (p.1,p.2.val))
  | _ => none

end DealCases
