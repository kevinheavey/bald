import LinkMutationMachine

/-! Values for Window validation. The output limit comes from the
mapping. The input limit and the actual input slice must come from
the same file. The slot is separate from the output until the test
for growth has been evaluated. -/
namespace LinkPatch.Validation.Window
open Aeneas.Control.Data Mutation

inductive V where
  | map | limit | operations | destinations | file | outputs | next | patch | mode
  | union | tail | zeroTo | offset | size | start | data | bytes | available
  | range | checkedRange | presentRange | output | length | label | checkedInput | gotInput | stop
  | reserved | checkedSlot | slot | slotEnd | outputEnd | extendsPast | empty | destination | pushed
  | previous | view | iterator | windows | step | window | beginAt | endAt | overlap | reversed | exceeds
  | bounds | source | value | validated | issued
  | residual | failure | message | format | error
  deriving DecidableEq, Repr

def place (e : Env V) : String → Option V
  | "(_115 as variant core::option::Option::Some)._0" => takeAs (e.lookup "_115") .next .patch
  | "(*_118).out_off" => takeAs (e.lookup "_118") .patch .offset
  | "(*_118).size" => takeAs (e.lookup "_118") .patch .size
  | "(*_118).src_off" => takeAs (e.lookup "_118") .patch .start
  | "(_124 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_124") .checkedRange .presentRange
  | "(_124 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_124") .checkedRange .residual
  | "(_134 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_134") .gotInput .stop
  | "(_134 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_134") .gotInput .residual
  | "(_149 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_149") .checkedSlot .slot
  | "(_149 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_149") .checkedSlot .residual
  | "(_123 as variant core::option::Option::Some)._0" =>
    takeAs (e.lookup "_123") .presentRange .output
  | "(*_121)" => takeAs (e.lookup "_121") .tail .zeroTo
  | "_148.end" => takeAs (e.lookup "_148") .slot .slotEnd
  | "_122.end" => takeAs (e.lookup "_122") .output .outputEnd
  | "(_182 as variant core::option::Option::Some)._0" => takeAs (e.lookup "_182") .step .window
  | "_185.start" => takeAs (e.lookup "_185") .window .beginAt
  | "_185.end" => takeAs (e.lookup "_185") .window .endAt
  | p => e.lookup p

def arg (e : Env V) : Arg → Option V
  | .copy s _ | .move s _ => place e s
  | .int .usize 0 => some .previous
  | _ => none

def call (name : String) (xs : List V) : Option V :=
  match name,xs with
  | "core::slice::{[T]}::len",[.map] => some .limit
  | "bald_output_patch_validate::section_output",[.offset,.size,.limit] => some .range
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.range] => some .checkedRange
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::len",[.output] => some .length
  | "bald_input_patch_bytes::{impl core::ops::deref::Deref<[u8]> for bald_input_patch_bytes::InputBytes}::deref",[.data] => some .bytes
  | "core::slice::{[T]}::len",[.bytes] => some .available
  | "bald_output_patch_validate::checked_end",[.start,.length,.available,.label] => some .checkedInput
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.checkedInput] => some .gotInput
  | "bald_output_patch_validate::section_slot",[.output,.zeroTo,.limit] => some .reserved
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.reserved] => some .checkedSlot
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::is_empty",[.slot] => some .empty
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::as_range",[.slot] => some .destination
  | "alloc::vec::{alloc::vec::Vec<T>}::push",[.destinations,.destination] => some .pushed
  | "bald_input_patch_spans::union::{bald_input_patch_spans::union::WindowUnion}::view",[.union] => some .view
  | "bald_input_patch_spans::union::{bald_input_patch_spans::union::WindowView<'_0>}::iter",[.view] => some .iterator
  | "core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, I> for I}::into_iter",[.iterator] => some .windows
  | "core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::next",[.windows] => some .step
  | "core::slice::index::{impl core::ops::index::Index<I, Clause0_Output> for [T]}::index",[.bytes,.bounds] => some .source
  | "alloc::vec::{alloc::vec::Vec<T>}::push",[.operations,.validated] => some .issued
  | "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual",[.residual] => some .failure
  | "core::fmt::{core::fmt::Arguments<'a>}::from_str",[.message] => some .format
  | "anyhow::__private::format_err",[.format] => some .error
  | _,_ => none

def pack (ty : String) (id : Option Nat) (fields : List V) : Option V :=
  match id,fields with
  | none,[.start,.stop] => do
    guard (ty == "core::ops::range::Range<usize>")
    return .bounds
  | none,[.output,.source,.view,.slot] => do
    guard (ty.startsWith "bald_output_patch_validate::ValidatedWindowPatch<")
    return .value
  | some 1,[.value] => do
    guard (ty.startsWith "bald_output_patch_validate::ValidatedPatchOperation<")
    return .validated
  | some 1,[.error] => some .failure
  | _,_ => none

def eval (e : Env V) : Rhs → Option V
  | .use a => arg e a
  | .other "&(*_118).mode" => takeAs (e.lookup "_118") .patch .mode
  | .other "&((*_119) as variant bald_input_cache_patch::PatchMode::Window).windows" =>
    takeAs (e.lookup "_119") .mode .union
  | .other "&((*_119) as variant bald_input_cache_patch::PatchMode::Window).zero_to" =>
    takeAs (e.lookup "_119") .mode .tail
  | .other "&(*_110).data" => takeAs (e.lookup "_110") .file .data
  | .other s => do
    if s.startsWith "&bald_output_patch_validate::validate_patch_plan::{promoted_const#2}" then return .label
    if s.startsWith "&bald_output_patch_validate::validate_patch_plan::{promoted_const#15}" then return .message
    e.lookup (← borrowed s)
  | .binary .lt a b => do
    match ← arg e a, ← arg e b with
    | .beginAt,.previous => some .overlap
    | .endAt,.beginAt => some .reversed
    | _,_ => none
  | .binary .gt a b => do
    match ← arg e a, ← arg e b with
    | .slotEnd,.outputEnd => some .extendsPast
    | .endAt,.length => some .exceeds
    | _,_ => none
  | .construct ty id xs => do pack ty id (← xs.mapM (arg e))
  | .call name xs => do call name (← xs.mapM (arg e))
  | _ => none

def machine : Machine V := ⟨eval, fun v => match v with
  | .range | .checkedInput | .reserved | .pushed | .view | .iterator | .step
  | .source | .issued => true
  | _ => false⟩

end LinkPatch.Validation.Window
