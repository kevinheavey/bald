import DriverNoDynamicInfoAuth
import Control_bald_layout_ifunc_aliases

/-! Normal branches for the two GOT merging strategies. The sum and
is_empty live-ins denote the lengths of the file vectors. The threshold
is a named MIR constant, 1 << 18 in got.rs. Only positivity is needed. -/
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Aeneas.Control Boolean Data Control_bald_layout_ifunc_aliases
open Control_bald_got_types Control_bald_layout_dyn_inputs
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def oneFile := project bool_fn_mergeFiles {
  entry := 5
  external := fun _ w => match w.value with
    | .call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_14" .other] =>
      some (.input "empty")
    | _ => none
  stop := fun pc => match pc with
    | 2 => some (.value false)
    | 8 => some (.value true)
    | _ => none }

def batchTree := project bool_fn_batch {
  entry := 3
  external := fun _ w => match w.value with
    | .binary .lt (.move "_6" .usize) (.read "bald_layout_ifunc_aliases::got::PARALLEL_DEMANDS" .usize) =>
      some (.input "small")
    | _ => none
  stop := fun pc => if pc == 5 then some (.value true) else none }

def boundedTree := project bool_fn_bounded {
  entry := 1
  external := fun _ w => match w.value with
    | .binary .lt (.move "_4" .usize) (.int .usize 64) => some (.input "small")
    | _ => none
  stop := fun pc => if pc == 3 then some (.value true) else none }

def skips (n : Nat) := observed oneFile (fun _ => n == 0)
def underLimit (total cutoff : Nat) := observed batchTree (fun _ => decide (total < cutoff))
def prefixCheck (n : Nat) := observed boundedTree (fun _ => decide (n < 64))

theorem emptyFile : skips 0 = some false ∧ prefixCheck 0 = some false ∧
    skips 1 = some true := by decide +kernel

theorem small (limit : Nat) (positive : 0 < limit) : underLimit 0 limit = some false := by
  unfold underLimit
  simp only [positive,decide_true]
  decide +kernel

theorem source :
    at? data_fn_collect 40 "_54" =
      some (.call "bald_got_types::{bald_got_types::GotTable}::new" [.move "_55" .other]) ∧
    at? data_fn_newGot 1 "_4" =
      some (.call "bald_got_types::{impl core::default::Default for bald_got_types::GotTable}::default" []) ∧
    field data_fn_newGot 2 "_0" 10 = some (.move "_4.authenticated" .other) ∧
    at? data_fn_bounded 0 "_4" = some (.call "core::slice::{[T]}::len" [.move "_5" .other]) ∧
    at? data_fn_batch 2 "_6" =
      some (.call "core::iter::traits::iterator::Iterator::sum" [.move "_7" .other]) ∧
    variant fn_mergeFiles 3 "_9" "core::option::Option::Some" = some 5 ∧
    at? data_fn_mergeFiles 5 "_14" = some (.other "&(*_12).got") := by decide +kernel

#print axioms emptyFile
#print axioms small
#print axioms source
end LinkReference.Equivalence.DriverNoDynamicInfo
