import LinkBuilderSectionValues

namespace LinkPatch.Builder.Iteration
open Mutation Aeneas.Control.Data

def call (name : String) (vs : List V) : Option V :=
  match name,vs with
  | "alloc::vec::into_iter::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::into_iter::IntoIter<T, A>}::next",[.parallel] => some .step
  | "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch",[.step] => some .present
  | "bald_input_types::{bald_input_types::SectionId}::from_usize_unchecked",[.index] => some .id
  | "bald_input_cache_fingerprint::{bald_input_cache_fingerprint::PatchBlobView<'_0>}::check",[.blob,.id] => some .check
  | "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index",[.sizes,.index] => some .sizePtr
  | "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index",[.hashes,.index] => some .secPtr
  | "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index",[.windowsHash,.index] => some .windowPtr
  | "bald_input_cache_patch::inspect",[.previous,.sec,.compare,.table] => some .selection
  | "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch",[.selection] => some .checkedEdit
  | "core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual",[.residual] => some .denied
  | "alloc::vec::{alloc::vec::Vec<T>}::push",[.drifted,.id] => some .drift
  | "bald_input_cache_fingerprint::{bald_input_cache_fingerprint::PatchBlobView<'_0>}::hash_field_offsets",[.blob,.id] => some .positions
  | "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch",[.positions] => some .atFields
  | "core::option::{core::option::Option<T>}::filter",[.sectionField,.changedSec] => some .keepSec
  | "core::option::{core::option::Option<T>}::map",[.keepSec,.placeSec] => some .secOff
  | "core::option::{core::option::Option<T>}::filter",[.windowField,.changedWindow] => some .keepWindow
  | "core::option::{core::option::Option<T>}::map",[.keepWindow,.placeWindow] => some .winOff
  | "std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get",[.jobs,.id] => some .job
  | "std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get",[.deletions,.id] => some .cuts
  | "bald_input_cache_patch::{bald_input_cache_patch::PatchSec}::refresh_only",[.secOff,.newHash,.winOff,.newWindow] => some .refresh
  | "alloc::vec::{alloc::vec::Vec<T>}::push",[.output,.refresh] => some .unplaced
  | "alloc::vec::{impl core::ops::index::IndexMut<I, Clause0_Output> for alloc::vec::Vec<T>}::index_mut",[.flags,.index] => some .patched
  | "bald_input_cache_patch::restore",[.sec,.base,.windows,.change] => some .op
  | "core::option::{core::option::Option<T>}::map",[.secOff,.saveSec] => some .secNote
  | "core::option::{core::option::Option<T>}::map",[.winOff,.saveWindow] => some .winNote
  | "alloc::vec::{alloc::vec::Vec<T>}::push",[.output,.row] => some .pushed
  | _,_ => none

def captured (ty : String) (index : Nat) (result : V) : Option V := do
  guard (ty.startsWith ("bald_input_cache_patch::build_patch_file::{closure#" ++ toString index ++ "}<"))
  return result

def pack (ty : String) (id : Option Nat) (vs : List V) : Option V :=
  match ty,id,vs with
  | "bald_input_cache_patch::Previous",none,[.check,.policy,.priorSize,.priorHash,.priorWindow] =>
    some .previous
  | "core::option::Option<bald_input_cache_patch::OutputPatch>",some 1,[.op] => some .opSome
  | "bald_input_cache_patch::PatchSec",none,[.opSome,.secNote,.winNote] => some .row
  | _,none,[.windows,.sec,.data,.jobs,.deletions,.id,.old] => captured ty 2 .compare
  | _,none,[.targets,.index,.id,.sym,.frames] => captured ty 3 .table
  | _,none,[.sec,.hashes,.index] => captured ty 4 .changedSec
  | _,none,[.sec,.windowsHash,.index] => captured ty 6 .changedWindow
  | _,none,[.origin] => captured ty 5 .placeSec <|> captured ty 7 .placeWindow
  | _,none,[.sec] => captured ty 11 .saveSec <|> captured ty 12 .saveWindow
  | _,_,_ => none

def eval (e : Env V) : Rhs → Option V
  | .use a => arg e a
  | .other s => reference e s
  | .call name xs => do call name (← xs.mapM (arg e))
  | .construct ty id xs => do pack ty id (← xs.mapM (arg e))
  | .binary (.add .panic) a b => do
    guard (arg e a = some .field)
    takeAs (arg e b) .width .advanced
  | .cast .u64 a => takeAs (arg e a) .body .len
  | .binary .ne a b => do
    guard (arg e a = some .length)
    takeAs (arg e b) .len .differs
  | _ => none

def machine : Machine V := ⟨eval,fun _ => true⟩

end LinkPatch.Builder.Iteration
