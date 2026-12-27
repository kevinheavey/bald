import DriverPostPolicyMoves

/-! Rejection controls run against the same extracted programs.
A Some enters invalidation and a partial link reaches format::validate.
The two Try residuals cannot use the successful caller segments. -/
namespace DriverPostPolicy
open Aeneas.Control Aeneas.Control.Data Control_bald_elf_partial_policy Control_bald_args_elf
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem active :
    walk fn_exports data_fn_exports 4 0 [(.variant "_6","core::option::Option::Some")] =
    some (exportsReads ++ [copy "_5" "(_6 as variant core::option::Option::Some)._0",
      put "_12" "&(*_1)",
      call "_11" "bald_input_storage::{bald_input_storage::LinkStorage}::invalidate_name_classes" ["_12"]],
      some 4) := by kernel_rfl

theorem partialLink :
    walk fn_reloc data_fn_reloc 3 0 [(.variant "_1","bald_args_elf::OutputKind::Relocatable")] =
      some ([⟨"_0", .use (.bool true)⟩], none) ∧
    walk fn_validate data_fn_validate 3 0 [bit "_5" true] =
      some ([copy "_6" "(*(*_1).elf).output_kind",
        call "_5" "bald_args_elf::{bald_args_elf::OutputKind}::is_relocatable" ["_6"],
        put "_9" "&(*_1)", copy "_10" "_4",
        call "_8" "bald_elf_partial_policy::format::validate" ["_9","_10"]], some 3) := by
  constructor <;> kernel_rfl

def residual (s : String) : Test × String := (.variant s, "core::ops::control_flow::ControlFlow::Break")

theorem errors :
    (caller 4 28 [residual "_104"]).map Prod.snd = some (some 2091) ∧
    (caller 8 436 [continued (slot 605), residual (slot 819)]).map Prod.snd = some (some 1835) ∧
    caller 10 28 [continued (slot 819)] = none := by
  refine ⟨?_,?_,?_⟩ <;> kernel_rfl

#print axioms active
#print axioms partialLink
#print axioms errors
end DriverPostPolicy
