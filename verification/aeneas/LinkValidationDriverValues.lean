import LinkMutationMachine

/-! Trace the file and section iterators, destinations, and operation
vector through validate_patch_plan. This path has no originals, code
rewrites, repairs, metadata or build ID. -/
namespace LinkPatch.Validation.Driver
open Mutation Aeneas.Control.Data

inductive V where
  | map | plan | pending | clean | loader | accepted | unit | destinations
  | originals | originalWrites | codes | codeList | repairs | repairWrites | fixed | fixes
  | rewrites | flat | sites | empty | iter | project | cloned | writes | field | fields | operations
  | optionalSlots | checkSlot | files | cursor | next | file | outputs | rows | row
  | metadata | item | build | buildFn | buildMap | transposed | built | buildId
  | mutable | key | sorted | two | pairs | predicate | overlap | label | format | error | failure
  | extra | repairsDone | turn | changes | rewritesDone | validated | done
  | arg | interval | start | stop | keyPair | previous | current | right | left
  deriving DecidableEq, Repr

def place (e : Env V) : String → Option V
  | "(_3 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_3") .clean .unit
  | "(_9 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_9") .accepted .unit
  | "(_18 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_18") .codes .codeList
  | "(_29 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_29") .fixed .fixes
  | "(_649 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_649") .built .buildId
  | "(_107 as variant core::option::Option::Some)._0" => takeAs (e.lookup "_107") .next .file
  | "(*_2).build_id" => takeAs (e.lookup "_2") .plan .build
  | "_2.0" => takeAs (e.lookup "_2") .arg .interval
  | "(*_3).start" => takeAs (e.lookup "_3") .interval .start
  | "(*_3).end" => takeAs (e.lookup "_3") .interval .stop
  | "(*_3)[copy _5].start" => do
    guard (e.lookup "_3" = some .interval)
    takeAs (e.lookup "_5") .current .right
  | "(*_3)[copy _7].end" => do
    guard (e.lookup "_3" = some .interval)
    takeAs (e.lookup "_7") .previous .left
  | p => e.lookup p

def arg (e : Env V) : Arg → Option V
  | .move p _ | .copy p _ => place e p
  | .int .usize 0 => some .previous
  | .int .usize 1 => some .current
  | .int .usize 2 => some .two
  | .constant s => do
    guard (s.startsWith "const bald_output_patch_validate::ValidatedPatchOperation::FieldWrite<")
    return .field
  | _ => none

def call (name : String) (xs : List V) : Option V :=
  match name,xs with
  | "bald_output_patch_validate::check_pending",[.plan] => some .pending
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.pending] => some .clean
  | "bald_output_patch_validate::loader::check",[.map,.plan] => some .loader
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.loader] => some .accepted
  | "alloc::vec::{alloc::vec::Vec<T>}::new",[] => some .destinations
  | "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref",[v] => some v
  | "bald_output_patch_validate::code_writes",[.map,.originals] => some .originalWrites
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.originalWrites] => some .codes
  | "bald_output_patch_validate::repair_writes",[.map,.repairs,.destinations] => some .repairWrites
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.repairWrites] => some .fixed
  | "core::slice::{[T]}::iter",[.rewrites] => some .iter
  | "core::iter::traits::iterator::Iterator::flat_map",[.iter,.project] => some .flat
  | "core::iter::traits::iterator::Iterator::collect",[.flat] => some .sites
  | "alloc::vec::{alloc::vec::Vec<T>}::is_empty",[.rewrites] => some .empty
  | "core::slice::{[T]}::iter",[.codeList] => some .writes
  | "core::iter::traits::iterator::Iterator::cloned",[.writes] => some .cloned
  | "core::iter::traits::iterator::Iterator::map",[.cloned,.field] => some .fields
  | "core::iter::traits::iterator::Iterator::collect",[.fields] => some .operations
  | "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter",[.files] => some .cursor
  | "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next",[.cursor] => some .next
  | "bald_input_cache_patch::{bald_input_cache_patch::PatchFile}::outputs",[.file] => some .outputs
  | "core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, I> for I}::into_iter",[.outputs] => some .rows
  | "core::iter::adapters::filter_map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::filter_map::FilterMap<I, F>}::next",[.rows] => some .row
  | "core::option::{core::option::Option<T>}::as_deref",[.metadata] => some .item
  | "core::option::{core::option::Option<T>}::map",[.build,.buildFn] => some .buildMap
  | "core::option::{core::option::Option<core::result::Result<T, E>>}::transpose",[.buildMap] => some .transposed
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.transposed] => some .built
  | "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut",[.destinations] => some .mutable
  | "core::slice::{[T]}::sort_unstable_by_key",[.mutable,.key] => some .sorted
  | "core::slice::{[T]}::windows",[.destinations,.two] => some .pairs
  | "core::iter::traits::iterator::Iterator::any",[.pairs,.predicate] => some .overlap
  | "core::fmt::{core::fmt::Arguments<'a>}::from_str",[.label] => some .format
  | "anyhow::__private::format_err",[.format] => some .error
  | "alloc::vec::{impl core::iter::traits::collect::IntoIterator<T, alloc::vec::into_iter::IntoIter<T, A>> for alloc::vec::Vec<T>}::into_iter",[.fixes] => some .fixes
  | "core::iter::traits::iterator::Iterator::map",[.fixes,.field] => some .extra
  | "alloc::vec::{impl core::iter::traits::collect::Extend<T> for alloc::vec::Vec<T>}::extend",[.operations,.extra] => some .repairsDone
  | "core::iter::traits::iterator::Iterator::map",[.iter,.turn] => some .changes
  | "alloc::vec::{impl core::iter::traits::collect::Extend<T> for alloc::vec::Vec<T>}::extend",[.operations,.changes] => some .rewritesDone
  | _,_ => none

def pack (ty : String) (id : Option Nat) (xs : List V) : Option V :=
  match id,xs with
  | none,[.start,.stop] => some .keyPair
  | none,[.operations,.buildId] => do
    guard (ty.startsWith "bald_output_patch_validate::ValidatedPatchPlan<")
    return .validated
  | some 0,[.validated] => some .done
  | some 1,[.error] => some .failure
  | some 0,[] => some .optionalSlots
  | none,[.optionalSlots,.map] => some .checkSlot
  | none,[.map,.destinations] => some .buildFn
  | none,[] =>
    let name := "bald_output_patch_validate::validate_patch_plan::"
    if ty.startsWith (name ++ "{closure#9}<") then some .key
    else if ty.startsWith (name ++ "{closure#10}<") then some .predicate
    else if ty.startsWith (name ++ "{closure#11}<") then some .turn
    else if ty.startsWith (name ++ "{closure}<") then some .project
    else none
  | _,_ => none

def eval (e : Env V) : Rhs → Option V
  | .use a => arg e a
  | .other "&(*_2).originals" => takeAs (e.lookup "_2") .plan .originals
  | .other "&(*_2).repairs" => takeAs (e.lookup "_2") .plan .repairs
  | .other "&(*_2).code_rewrites" => takeAs (e.lookup "_2") .plan .rewrites
  | .other "&(*_2).files" => takeAs (e.lookup "_2") .plan .files
  | .other "&(*_2).metadata" => takeAs (e.lookup "_2") .plan .metadata
  | .other "&_17._0" => takeAs (e.lookup "_17") .codeList .codeList
  | .other s => do
    if s.startsWith "&bald_output_patch_validate::validate_patch_plan::{promoted_const#10}" then return .label
    e.lookup (← borrowed s)
  | .binary .lt a b => do
    guard (arg e a = some .right)
    takeAs (arg e b) .left .overlap
  | .construct ty id xs => do pack ty id (← xs.mapM (arg e))
  | .call name xs => do call name (← xs.mapM (arg e))
  | _ => none

def machine : Machine V := ⟨eval,fun v => match v with
  | .pending | .loader | .originalWrites | .repairWrites | .operations | .cursor
  | .next | .outputs | .rows | .row | .item | .built | .sorted | .pairs
  | .overlap | .repairsDone | .rewritesDone => true
  | _ => false⟩

end LinkPatch.Validation.Driver
