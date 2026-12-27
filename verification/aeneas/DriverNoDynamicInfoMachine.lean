import DriverNoDynamicInfoLink
import Control_bald_layout
import Control_bald_elf_types
import Control_bald_ppc64_toc_plan

/-! The optional PowerPC plan can copy slots between collect and
requires_dynamic. Observe its source on the initial and far-GOT passes
and exclude the subsequent PPC replan on an x86-64 layout. -/
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Aeneas.Control Boolean Data Control_bald_layout Control_bald_elf_types
open Control_bald_ppc64_toc_plan Control_bald_layout_dyn
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def isPower (arch : String) : Option Bool := do
  let pc ← variant fn_ppc 0 "_1" ("bald_elf_types::Arch::" ++ arch)
  let .use (.bool b) ← at? data_fn_ppc pc "_0" | none
  return b

/-- Stop before examining the layout-specific table sizes on PowerPC. -/
def powerGate := project bool_fn_mayNeed {
  external := fun _ w => match w.value with
    | .call "bald_elf_types::{bald_elf_types::Arch}::is_ppc64" [.move "_3" .other] =>
      some (.input "power")
    | _ => none
  stop := fun pc => if pc == 2 then some (.value true) else none }

def reachesTocTest (arch : String) := do
  let b ← isPower arch
  observed powerGate (fun _ => b)

theorem x86 :
    at? data_fn_mayNeed 0 "_3" = some (.use (.copy "(*_1).target.arch" .other)) ∧
    reachesTocTest "X86_64" = some false ∧ reachesTocTest "Ppc64" = some true ∧
    at? data_fn_computeLayout 49 "_84" =
      some (.call "bald_ppc64_toc_plan::may_need" [.move "_85" .other]) ∧
    bool_fn_computeLayout.edge? 50 = some (.branch (.move "_84" .bool) 51 121) := by
  decide +kernel

def noPlan (pc : Nat) (dest tuple plan : String) : Bool := Id.run do
  let some (.call "bald_layout::compute_impl" args) := at? data_fn_computeLayout pc dest | return false
  let some (.construct _ (some 0) []) := at? data_fn_computeLayout pc plan | return false
  return args[6]? == some (.move tuple .other) &&
    field data_fn_computeLayout pc tuple 1 == some (.move plan .other)

open private Control_bald_layout_dyn.blocks0_1 from Control_bald_layout_dyn

theorem noCopy :
    noPlan 4 "_21" "_28" "_30" = true ∧ noPlan 19 "_63" "_70" "_74" = true ∧
    at? data_fn_implement 0 "_10" = some (.use (.copy "_7.1" .other)) ∧
    at? data_fn_implement 0 "_22" = some (.other "&_10") ∧
    field data_fn_implement 0 "_19" 2 = some (.move "_22" .other) ∧
    at? data_fn_replan 1 "_8" = some (.use (.copy "(*(*_1)._2)" .other)) ∧
    moved data_fn_replan 1 "_4.dynamic.scan.ppc64_tocs" "_8" = true ∧
    variant Control_bald_layout_dyn.blocks0_1 4 "_8.scan.ppc64_tocs" noneTag = some 24 := by
  decide +kernel

#print axioms x86
#print axioms noCopy
end LinkReference.Equivalence.DriverNoDynamicInfo
