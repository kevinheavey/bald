import DriverNoDynamicInfoRoute
import Control_bald_args_elf
import Control_bald_elf_link_options

/-! ELF argument fields read by elf-link-options::build. The command
correspondence is at OutputKind, ld_lld, export_dynamic and the presence
of a dynamic-list request. No interpreter spelling is assumed. -/
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Aeneas.Control Data Control_bald_args_elf Control_bald_elf_link_options
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def classify (fn : Aeneas.Control.Program) (t : Table) (tag : String) : Option Bool := do
  let pc ← variant fn 0 "_1" ("bald_args_elf::OutputKind::" ++ tag)
  let .use (.bool b) ← at? t pc "_0" | none
  return b

def imageFlags (kind : SystemLink.Output) : Option (Bool × Bool) := do
  let tag := match kind with
    | .exec => "Executable"
    | .pie => "Pie"
    | .shared => "Shared"
  let p ← classify fn_isPie data_fn_isPie tag
  let s ← classify fn_isShared data_fn_isShared tag
  return (p,s)

theorem classification (kind : SystemLink.Output) :
    imageFlags kind = some (kind == .pie, kind == .shared) := by
  cases kind <;> decide +kernel

theorem flagAgreement (kind : SystemLink.Output) (l : Command.Loading) (supplied empty : Bool)
    (keep : List (String × Bool) → Bool) :
    let e := switches kind l supplied empty keep
    imageFlags kind = some (e "pie",e "shared") ∧ observed pic e = some kind.pic := by
  refine ⟨classification kind,?_⟩
  rw [position]
  cases kind <;> rfl

#print axioms classification
#print axioms flagAgreement

theorem fromElf :
    at? data_fn_linkOptions 950 "_1053" = some (.use (.copy "(*(*_6).elf).output_kind" .other)) ∧
    at? data_fn_linkOptions 950 "_1052" =
      some (.call "bald_args_elf::{bald_args_elf::OutputKind}::is_pie" [.move "_1053" .other]) ∧
    at? data_fn_linkOptions 992 "_1123" = some (.use (.copy "(*(*_6).elf).output_kind" .other)) ∧
    at? data_fn_linkOptions 992 "_1122" =
      some (.call "bald_args_elf::{bald_args_elf::OutputKind}::is_shared" [.move "_1123" .other]) ∧
    field data_fn_linkOptions 995 "_1029" 5 = some (.move "_1052" .bool) ∧
    field data_fn_linkOptions 995 "_1029" 26 = some (.move "_1122" .bool) ∧
    at? data_fn_linkOptions 1095 "_1270" =
      some (.use (.copy "(*(*_6).elf).linking.ld_lld" .bool)) ∧
    at? data_fn_linkOptions 1096 "_1274" =
      some (.use (.copy "(*(*_6).elf).linking.export_dynamic" .bool)) ∧
    field data_fn_linkOptions 1118 "_1215" 26 = some (.move "_1270" .bool) ∧
    field data_fn_linkOptions 1118 "_1215" 29 = some (.move "_1274" .bool) ∧
    at? data_fn_linkOptions 1127 "_1345" = some (.other "&(*(*_6).elf)") ∧
    at? data_fn_linkOptions 1128 "_1344" =
      some (.call "bald_elf_common_policy::dynamic_list" [.move "_1345" .other,.move "_1346" .bool]) ∧
    field data_fn_linkOptions 1131 "_1323" 9 = some (.move "_1344" .other) := by decide +kernel

theorem toOptions :
    moved data_fn_linkOptions 1134 "_1380" "_1029" = true ∧
    moved data_fn_linkOptions 1134 "_1382" "_1215" = true ∧
    moved data_fn_linkOptions 1134 "_1383" "_1323" = true ∧
    field data_fn_linkOptions 1134 "_1377" 2 = some (.move "_1380" .other) ∧
    field data_fn_linkOptions 1134 "_1377" 4 = some (.move "_1382" .other) ∧
    field data_fn_linkOptions 1134 "_1377" 5 = some (.move "_1383" .other) := by decide +kernel

#print axioms fromElf
#print axioms toOptions
end LinkReference.Equivalence.DriverNoDynamicInfo
