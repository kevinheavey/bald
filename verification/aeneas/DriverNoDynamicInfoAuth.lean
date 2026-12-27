import DriverNoDynamicInfoProjection
import Control_bald_got_types
import Control_bald_elf_common_policy

/-! Authenticate the operands of the predicate summaries. These facts are
about MIR, not a functional translation of Vec, the parallel collector or
the GOT merger. For the latter we will require provenance of cold entries. -/
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Aeneas.Control Boolean Data Control_bald_layout_dyn Control_bald_layout_dyn_inputs
open Control_bald_aarch64_pauth_got Control_bald_got_types Control_bald_elf_common_policy
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def insertTree := project bool_fn_collect {
  entry := 616
  inputs := [(localName "_541.has_auth_data" "_540.has_auth_data", .input "auth")]
  stop := fun pc => match pc with
    | 617 => some (.value true)
    | 629 => some (.value false)
    | _ => none }

def insertSites (b : Bool) := observed insertTree (fun _ => b)

theorem insertion (b : Bool) : insertSites b = some b := by cases b <;> decide +kernel

def coldIndex : Bool :=
  let index := localName "_267" "_266"
  let sites := localName "_840" "_839"
  let output := localName "_823" "_822"
  let got := localName "_833" "_832"
  let initial := at? data_fn_collect 197 index
  (match initial with | some (.construct _ (some 0) []) => true | _ => false) &&
  at? data_fn_collect 619 (localName "_563" "_562") == some (.other ("&two-phase-mut " ++ index)) &&
  moved data_fn_collect 533 sites index &&
  field data_fn_collect 533 output 16 == some (.move sites .other) &&
  moved data_fn_collect 533 got "_54" &&
  field data_fn_collect 533 output 9 == some (.move got .other) &&
  moved data_fn_shape 18 "_46" "_50.auth_data_sites" &&
  moved data_fn_shape 18 "_39" "_50.got" &&
  moved data_fn_shape 18 "_37" "_50.preemptible" &&
  at? data_fn_shape 24 "_77" == some (.other "&_46") &&
  at? data_fn_shape 24 "_76" ==
    some (.call "core::option::{core::option::Option<T>}::as_deref" [.move "_77" .other]) &&
  at? data_fn_shape 47 "_105" == some (.other "&_39") &&
  at? data_fn_shape 47 "_104" == some (.other "&(*_105)") &&
  at? data_fn_shape 49 "_103" == some (.call "bald_aarch64_pauth_got::requires_dynamic"
    [.move "_104" .other,.move "_106" .other,.move "_109" .other,.move "_110" .other])

theorem collector : coldIndex = true := by decide +kernel

theorem anyCall :
    at? data_fn_authenticated 0 "_4" = some (.other "&(*_1).authenticated") ∧
    at? data_fn_authenticated 0 "_3" =
      some (.call "core::option::{core::option::Option<T>}::as_deref" [.move "_4" .other]) ∧
    at? data_fn_authenticated 1 "_5" =
      some (.other "unsize_cast<&'22 [(bald_got_key::AuthEntry, u64)], 0usize>(move _6)") ∧
    at? data_fn_authenticated 1 "_2" = some (.call "core::option::{core::option::Option<T>}::map_or"
      [.move "_3" .other,.move "_5" .other,
        .constant "const alloc::vec::{alloc::vec::Vec<T>}::as_slice<'50, (bald_got_key::AuthEntry, u64), alloc::alloc::Global>"]) ∧
    at? data_fn_requiresGot 0 "_8" =
      some (.call "bald_got_types::{bald_got_types::GotTable}::authenticated" [.move "_9" .other]) ∧
    at? data_fn_requiresGot 1 "_7" = some (.other "&(*_8) with_metadata(read _8.metadata)") ∧
    at? data_fn_requiresGot 1 "_6" = some (.call "core::slice::{[T]}::iter" [.move "_7" .other]) ∧
    at? data_fn_requiresGot 2 "_5" = some (.other "&two-phase-mut _6") ∧
    at? data_fn_requiresGot 2 "_0" =
      some (.call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any"
        [.move "_5" .other,.move "_10" .other]) := by decide +kernel

theorem optionInputs :
    at? data_fn_dynamicList 0 "_4" = some (.other "&(*_1).dynamic.dynamic_list") ∧
    at? data_fn_dynamicList 0 "_3" =
      some (.call "core::option::{core::option::Option<T>}::as_ref" [.move "_4" .other]) ∧
    at? data_fn_dynamicList 1 "_0" =
      some (.call "core::option::{core::option::Option<T>}::filter" [.move "_3" .other,.move "_5" .other]) ∧
    at? data_fn_shape 0 "_16" = some (.use (.copy "_8.output" .other)) ∧
    at? data_fn_shape 58 "_123" = some (.other "&(*_3) with_metadata(read _3.metadata)") := by
  decide +kernel

/-- Run the actual false arm after Option::as_deref on a missing index. -/
def noCount := project bool_fn_shape {
  entry := 46
  stop := fun pc => if pc == 47 then some (.place "_75") else none }

theorem records : observed noCount (fun _ => false) = some false := by decide +kernel

#print axioms insertion
#print axioms collector
#print axioms anyCall
#print axioms optionInputs
#print axioms records
end LinkReference.Equivalence.DriverNoDynamicInfo
