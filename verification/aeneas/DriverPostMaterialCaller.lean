import DriverPostPolicyBridge
import Control_bald_input_load

/-! GNU caller after the two lazy writes. The no-report input is
diagnostics.print_dependencies at bb178, distinct from dependency_file.
The cut at bb491 precedes construction of the apply closure. -/
namespace DriverPostMaterial
open DriverPostPolicy Aeneas Aeneas.Std Result Control Control.Data Control_bald_elf_finish
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

reach blocks0_11 blocks0_29 blocks0_30 from Control_bald_elf_finish in Control_bald_elf_finish

def window (pc : Nat) : Option Block := do
  let page ← match pc / 16 with
    | 11 => some blocks0_11
    | 29 => some blocks0_29
    | 30 => some blocks0_30
    | _ => none
  page[pc % 16]?.join

def run := steps window data_fn_finish

def thenCall (dest test capture : Nat) : Write :=
  ⟨slot dest, .call "core::bool::{bool}::then" [.move (slot test) .bool, mov (slot capture)]⟩

def reportInit : List Write :=
  [copy (slot 335) "(*(*_153).elf).diagnostics.print_dependencies" .bool,
   put (slot 337) ("&" ++ slot 299),
   ⟨slot 336, .construct ("bald_elf_finish::finish_link_expanded::{closure#6}" ++
      if slot 334 == "_334" then "<'7241, '7242, '7243, '7244, '7245, '7246, '7247, '7248, '7249, '7250>"
      else "<'7244, '7245, '7246, '7247, '7248, '7249, '7250, '7251, '7252, '7253>")
      none [mov (slot 337)]⟩, thenCall 334 335 336]

def gnu : List Write :=
  [copy (slot 862) "(*(*_153).elf).linking.ld_lld" .bool, ⟨slot 861, .use (.bool false)⟩,
   put (slot 866) "&(*_1)", put (slot 867) ("&" ++ slot 602), put (slot 868) "&_24",
   put (slot 869) "&(*(*_153).elf)", put (slot 870) ("&" ++ slot 544),
   put (slot 871) "&_12", put (slot 872) "&_13",
   ⟨slot 865, .construct "bald_elf_finish::finish_link_expanded::{closure#17}<'11313, '11314, '11315, '11316, '11317, '11318, '11319, '11320, '11321, '11322, '11323, '11324, '11325, '11326, '11327, '11328, '11329, '11330, '11331, '11332, '11333, '11334, '11335, '11336>"
      none ([866,867,868,869,870,871,872].map (mov ∘ slot))⟩,
   thenCall 860 861 865,
   ⟨slot 873, .construct "core::option::Option<bald_symbol_insertion::Replayed>" (some 0) []⟩,
   put (slot 874) ("&" ++ slot 334)]

def reportPlace := "(*" ++ slot 874 ++ ")"

theorem storageRead :
    walk Control_bald_input_load.fn_storage Control_bald_input_load.data_fn_storage 1 0 [] =
      some ([copy "_0" "(*_1).storage"], none) := rfl

theorem setup :
    at? data_fn_finish 1 "_12" = some (.use (mov "_8.lld_symbol_names")) ∧
    run 1 178 [] = some (reportInit, some 179) := by
  constructor <;> kernel_rfl

theorem skip :
    run 5 464 [bit (slot 862) false, absent reportPlace] = some (gnu, some 491) := by
  kernel_rfl

/-- The two closures capture shared references. Neither is called,
even if either implementation would fail or diverge. -/
theorem quiet {C D P R : Type} (clone : core.ops.function.FnOnce C Unit D) (c : C)
    (plan : core.ops.function.FnOnce P Unit R) (p : P) :
    core.bool.Bool.then clone false c = ok none ∧
    core.bool.Bool.then plan false p = ok none := ⟨rfl,rfl⟩

theorem alternatives :
    run 1 464 [bit (slot 862) true] =
      some ([copy (slot 862) "(*(*_153).elf).linking.ld_lld" .bool], some 465) ∧
    run 4 464 [bit (slot 862) false, (.variant reportPlace, "core::option::Option::Some")] =
      some (gnu, some 470) ∧
    at? data_fn_finish 473 (slot 877) =
      some (.call "bald_elf_reports::dependencies::print_dependencies" [mov (slot 878),mov (slot 879)]) := by
  exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- Caller places live across the handoff. The sole mutable borrow
is _12, whose return value is checked by the functional translation.
Reject a direct assignment to a root or any of its fields. -/
def live := ["_1", "_2", "_3", "_4", "_6", "_12", "_13", "_24", "_26", "_27", "_28",
  "_30", "_153", slot 334, slot 544, slot 601, slot 602, slot 603]

def carried {α : Type} (before : String → α) (callSite post : Trace) : Option (List α) := do
  let (ws, some 464) ← callSite | none
  let (ys, some 491) ← post | none
  guard (!((ws ++ ys).any fun w => live.any fun root =>
    w.place == root || (root ++ ".").toList.isPrefixOf w.place.toList))
  return live.map before

theorem frame {α : Type} (before : String → α) :
    carried before (caller 4 460 []) (run 5 464 [bit (slot 862) false, absent reportPlace]) =
      some (live.map before) := by
  rw [shared,skip]
  rfl

#print axioms frame
#print axioms storageRead
#print axioms setup
#print axioms skip
#print axioms quiet
#print axioms alternatives
end DriverPostMaterial
