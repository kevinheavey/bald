import DriverPostMaterialBridge
import DriverPostMaterialCases
import DriverPostPolicyWitness
import Control_bald_symbol_insertion_names

/-! A nonempty table survives the actual policy writes. Instantiate
the callee at that precise resolution, with a failing storage query. -/
namespace DriverPostMaterial
open Aeneas Aeneas.Std Result DriverPostPolicy DriverPostPolicyCases
open Control_bald_symbol_insertion_names
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def partsRead :=
  [put "_8" "&(*_1).parts", call "_7" "alloc::vec::{alloc::vec::Vec<T>}::is_empty" ["_8"]]

def pendingRead :=
  [put "_10" "&(*_1).deferred", call "_9" "alloc::vec::{alloc::vec::Vec<T>}::is_empty" ["_10"]]

theorem early :
    walk fn_material data_fn_material 6 0 [bit "_7" true,bit "_9" true] =
      some (partsRead ++ pendingRead ++ [⟨"_0", .construct "()" none []⟩], none) ∧
    walk fn_material data_fn_material 2 0 [bit "_7" false] = some (partsRead, some 6) ∧
    walk fn_material data_fn_material 4 0 [bit "_7" true,bit "_9" false] =
      some (partsRead ++ pendingRead, some 5) := ⟨rfl,rfl,rfl⟩

section
open bald_symbol_insertion_names DriverPostMaterialCases

def one : alloc.vec.Vec Unit := .from [()] (by simp; scalar_tac)

theorem rejects :
    let invoke := fun x : Insertions (σ := Unit) =>
      deferred.Insertions.materialize_for_link x () () one.deref one.deref ()
    invoke {initial with parts := one} = fail .panic ∧
    invoke {initial with deferred := one} = fail .panic := by
  have fails : bald_input_storage.LinkStorage.has_ifunc_definitions (σ := Unit) () = fail .panic := rfl
  simp [deferred.Insertions.materialize_for_link, alloc.vec.Vec.is_empty, alloc.vec.Vec.length,
    initial, one, fails]

end

abbrev Example := Boundary Unit Unit Unit Unit Unit Unit Unit

local instance : bald_symbol_insertion_names.Foreign Example := operands
local instance : bald_symbol_insertion_names.Calls Example :=
  ⟨fun _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ _ => fail .panic⟩

theorem witness :
    let ins := initial (σ := Example)
    ∃ a : bald_elf_partial_policy.bald_args_elf.LinkArgs (σ := Unit), Projected a ∧
    ∃ next, afterStores names (.from [Slice.from [65#u8] (by simp; scalar_tac)] (by simp; scalar_tac))
        (.from [] (by simp)) = some next ∧
      next.globals.val = [()] ∧ next.file_globals.val.map (·.val) = [[()]] ∧
      bald_symbol_insertion_names.deferred.Insertions.materialize_for_link
        ins () () one.deref one.deref next = ok ins := by
  obtain ⟨a,h⟩ := possible seed
  refine ⟨a,h,?_⟩
  unfold afterStores
  rw [installed]
  have e := empty (σ := Example)
  exact ⟨_,rfl,rfl,rfl,unchanged _ e.2.1 e.2.2 _ _ _ _ _⟩

#print axioms early
#print axioms rejects
#print axioms witness
end DriverPostMaterial
