import DriverNoDynamicInfoMerge
import Control_bald_reloc_scan_loop
import Control_bald_reloc_scan

/-! The serial Demands::finish move and the alternative prefix path.
A false bounded_global_prefix short-circuits before the all test and
bool::then does not take the vector. A short vector also bypasses the
only GOT edits in ScanResult::deduped. -/
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Aeneas.Control Boolean Data Control_bald_reloc_scan_loop Control_bald_reloc_scan
open Control_bald_layout_dyn_inputs
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def pendingTree := project bool_fn_finishMerge {
  entry := 2
  inputs := [("_5", .input "bounded")]
  stop := fun pc => match pc with
    | 3 => some (.value true)
    | 8 => some (.place "_4")
    | _ => none }

def dedupTree := project bool_fn_deduped {
  entry := 1
  external := fun _ w => match w.value with
    | .binary .gt (.move "_3" .usize) (.int .usize 8) => some (.input "large")
    | _ => none
  stop := fun pc => match pc with
    | 2 => some (.value true)
    | 7 => some (.value false)
    | _ => none }

def takeOrEdit (n : Nat) : Option Bool := do
  let b ← prefixCheck n
  let pending ← observed pendingTree (fun _ => b)
  let edit ← observed dedupTree (fun _ => decide (n > 8))
  return pending || edit

theorem unchanged : takeOrEdit 0 = some false ∧ takeOrEdit 9 = some true := by decide +kernel

theorem dispatch :
    at? data_fn_finishMerge 1 "_5" = some (.call "bald_got_types::bounded_global_prefix"
      [.move "_6" .other,.move "_10" .usize]) ∧
    at? data_fn_finishMerge 8 "_3" = some (.call "core::bool::{bool}::then"
      [.move "_4" .bool,.move "_18" .other]) ∧
    at? data_fn_finishMerge 9 "_20" = some (.call
      "bald_reloc_scan_loop::demands::{bald_reloc_scan_loop::demands::Demands}::finish" [.move "_21" .other]) ∧
    variant fn_finishMerge 10 "_3" noneTag = some 21 ∧
    moved data_fn_finishMerge 21 "_0" "_20" = true ∧
    moved data_fn_finishDemands 0 "_4" "_1.got" = true ∧
    field data_fn_finishDemands 0 "_2" 1 = some (.move "_4" .other) ∧
    field data_fn_finishDemands 0 "_2" 3 = some (.bool false) ∧
    at? data_fn_finishDemands 0 "_12" = some (.use (.copy "_1.has_auth_data" .bool)) ∧
    field data_fn_finishDemands 0 "_2" 10 = some (.move "_12" .bool) ∧
    at? data_fn_finishDemands 9 "_0" = some (.call "bald_reloc_scan::{bald_reloc_scan::ScanResult}::deduped"
      [.move "_2" .other]) ∧
    at? data_fn_deduped 0 "_4" = some (.other "&_1.got") ∧
    at? data_fn_deduped 0 "_3" = some (.call "alloc::vec::{alloc::vec::Vec<T>}::len" [.move "_4" .other]) := by
  decide +kernel

def callee (t : Table) (pc : Nat) (dst : String) : Option String := do
  let .call name _ ← at? t pc dst | none
  return name

theorem mergeCalls :
    callee data_fn_collect 320 (localName "_471" "_470") =
      some "bald_layout_ifunc_aliases::got::merge_all_global_addresses" ∧
    at? data_fn_collect 323 (localName "_497" "_496") =
      some (.use (.copy (localName "_471" "_470") .bool)) ∧
    bool_fn_collect.edge? 323 =
      some (.branch (.move (localName "_497" "_496") .bool) 335 324) ∧
    callee data_fn_collect 330 (localName "_499" "_498") =
      some "bald_layout_ifunc_aliases::got::merge_files" ∧
    callee data_fn_collect 637 (localName "_562" "_561") =
      some "core::option::{core::option::Option<T>}::get_or_insert_with" := by decide +kernel

#print axioms unchanged
#print axioms dispatch
#print axioms mergeCalls
end LinkReference.Equivalence.DriverNoDynamicInfo
