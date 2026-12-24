import LayoutImportFlags

/-! Two files that use one import twice, and another once. -/
open Aeneas Aeneas.Std Result bald_layout_import_flags
namespace ImportListsCases

private def none_ {T : Type} : alloc.vec.Vec T := .from [] (by simp)

private def file (uses : List (Nat × bald_layout_types.ImportKind)) (small : uses.length ≤ Std.Usize.max) : bald_reloc_scan.ScanResult :=
  ⟨none,none_,none,true,false,false,none_,none,.from (uses.map fun u => (⟨BitVec.ofNat 32 u.1⟩,u.2)) (by simpa using small),none_,false,false,0#u8,false,false,none_,none⟩

/-- The order of the imports, and the bits of the first. -/
def ImportsTwice : Option (List Nat × List Nat) :=
  match (sparse_imports (.from [file [(5,.Got),(3,.Direct)] (by simp; scalar_tac),file [(5,.PltCall)] (by simp; scalar_tac)] (by simp; scalar_tac))).match with
  | .ok (.Sparse m,order) => some (order.val.map (·.val),(m.entries.filter (·.1.val == 5)).map (·.2.val))
  | _ => none

end ImportListsCases
