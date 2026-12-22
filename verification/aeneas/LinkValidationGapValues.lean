import LinkMutationMachine

/-! Provenance of each checked value in the selective-copy arm.
The previous ends in the two coordinate systems have distinct
symbols, as do the start of the section, the destination within it,
and the absolute source and destination of the copy. -/
namespace LinkPatch.Validation.Gap
open Aeneas.Control.Data Mutation

inductive V where
  | map | limit | operations | destinations | file | outputs | next | patch | mode
  | copies | tail | zeroTo | offset | size | start | data | bytes | available
  | range | checkedRange | presentRange | output | length | base
  | reserved | checkedSlot | slot | slotEnd | outputEnd | extendsPast | empty | destination | pushed
  | zero | pair | prevSrc | prevDst | count | allocated | iterator | step | copy
  | first | last | dest | sub | subLabel | diff | checkedDiff | len
  | destLabel | destEnd | checkedDest | stop | srcOverlap | dstOverlap | ends
  | add | addLabel | absolute | checkedStart | beginAt | srcLabel | srcEnd | checkedEnd | endAt
  | destStart | destStop | target | bounds | source | validatedCopy | copied
  | value | validated | issued | residual | failure | message | format | error
  deriving DecidableEq, Repr

def place (e : Env V) : String → Option V
  | "(_115 as variant core::option::Option::Some)._0" => takeAs (e.lookup "_115") .next .patch
  | "(*_118).out_off" => takeAs (e.lookup "_118") .patch .offset
  | "(*_118).size" => takeAs (e.lookup "_118") .patch .size
  | "(*_118).src_off" => takeAs (e.lookup "_118") .patch .start
  | "(*_218)" => takeAs (e.lookup "_218") .tail .zeroTo
  | "(_220 as variant core::option::Option::Some)._0" =>
    takeAs (e.lookup "_220") .presentRange .output
  | "_230.end" => takeAs (e.lookup "_230") .slot .slotEnd
  | "_219.start" => takeAs (e.lookup "_219") .output .base
  | "_219.end" => takeAs (e.lookup "_219") .output .outputEnd
  | "_260.0" => takeAs (e.lookup "_260") .pair .prevSrc
  | "_260.1" => takeAs (e.lookup "_260") .pair .prevDst
  | "(_267 as variant core::option::Option::Some)._0" => takeAs (e.lookup "_267") .step .copy
  | "(*_270).input_start" => takeAs (e.lookup "_270") .copy .first
  | "(*_270).input_end" => takeAs (e.lookup "_270") .copy .last
  | "(*_270).output_start" => takeAs (e.lookup "_270") .copy .dest
  | "_303.0" => takeAs (e.lookup "_303") .ends .last
  | "_303.1" => takeAs (e.lookup "_303") .ends .stop
  | "(_221 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_221") .checkedRange .presentRange
  | "(_221 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_221") .checkedRange .residual
  | "(_231 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_231") .checkedSlot .slot
  | "(_231 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_231") .checkedSlot .residual
  | "(_272 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_272") .checkedDiff .len
  | "(_272 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_272") .checkedDiff .residual
  | "(_281 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_281") .checkedDest .stop
  | "(_281 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_281") .checkedDest .residual
  | "(_309 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_309") .checkedStart .beginAt
  | "(_309 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_309") .checkedStart .residual
  | "(_318 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_318") .checkedEnd .endAt
  | "(_318 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_318") .checkedEnd .residual
  | p => e.lookup p

def arg (e : Env V) : Arg → Option V
  | .copy s _ | .move s _ => place e s
  | .int .usize 0 => some .zero
  | _ => none

def call (name : String) (xs : List V) : Option V :=
  match name,xs with
  | "core::slice::{[T]}::len",[.map] => some .limit
  | "bald_output_patch_validate::section_output",[.offset,.size,.limit] => some .range
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.range] => some .checkedRange
  | "bald_output_patch_validate::section_slot",[.output,.zeroTo,.limit] => some .reserved
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.reserved] => some .checkedSlot
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::is_empty",[.slot] => some .empty
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::as_range",[.slot] => some .destination
  | "alloc::vec::{alloc::vec::Vec<T>}::push",[.destinations,.destination] => some .pushed
  | "alloc::vec::{alloc::vec::Vec<T>}::len",[.copies] => some .count
  | "alloc::vec::{alloc::vec::Vec<T>}::with_capacity",[.count] => some .allocated
  | "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter",[.copies] => some .iterator
  | "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next",[.iterator] => some .step
  | "core::num::{usize}::checked_sub",[.last,.first] => some .sub
  | "anyhow::context::{impl anyhow::Context<T, !> for core::option::Option<T>}::context",[.sub,.subLabel] => some .diff
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.diff] => some .checkedDiff
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::len",[.output] => some .length
  | "bald_output_patch_validate::checked_end",[.dest,.len,.length,.destLabel] => some .destEnd
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.destEnd] => some .checkedDest
  | "core::num::{usize}::checked_add",[.start,.first] => some .add
  | "anyhow::context::{impl anyhow::Context<T, !> for core::option::Option<T>}::context",[.add,.addLabel] => some .absolute
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.absolute] => some .checkedStart
  | "bald_input_patch_bytes::{impl core::ops::deref::Deref<[u8]> for bald_input_patch_bytes::InputBytes}::deref",[.data] => some .bytes
  | "core::slice::{[T]}::len",[.bytes] => some .available
  | "bald_output_patch_validate::checked_end",[.beginAt,.len,.available,.srcLabel] => some .srcEnd
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.srcEnd] => some .checkedEnd
  | "core::slice::index::{impl core::ops::index::Index<I, Clause0_Output> for [T]}::index",[.bytes,.bounds] => some .source
  | "alloc::vec::{alloc::vec::Vec<T>}::push",[.allocated,.validatedCopy] => some .copied
  | "alloc::vec::{alloc::vec::Vec<T>}::push",[.operations,.validated] => some .issued
  | "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual",[.residual] => some .failure
  | "core::fmt::{core::fmt::Arguments<'a>}::from_str",[.message] => some .format
  | "anyhow::__private::format_err",[.format] => some .error
  | _,_ => none

def pack (ty : String) (id : Option Nat) (fields : List V) : Option V :=
  match id,fields with
  | none,[.zero,.zero] => do
    guard (ty == "()<usize, usize>")
    return .pair
  | none,[.last,.stop] => do
    guard (ty == "()<usize, usize>")
    return .ends
  | none,[.destStart,.destStop] => do
    guard (ty == "bald_output_patch_validate::ValidatedRange")
    return .target
  | none,[.beginAt,.endAt] => do
    guard (ty == "core::ops::range::Range<usize>")
    return .bounds
  | none,[.target,.source] => do
    guard (ty.startsWith "bald_output_patch_validate::ValidatedCopy<")
    return .validatedCopy
  | none,[.output,.allocated,.slot] => do
    guard (ty.startsWith "bald_output_patch_validate::ValidatedGapsPatch<")
    return .value
  | some 2,[.value] => do
    guard (ty.startsWith "bald_output_patch_validate::ValidatedPatchOperation<")
    return .validated
  | some 1,[.error] => some .failure
  | _,_ => none

def eval (e : Env V) : Rhs → Option V
  | .use a => arg e a
  | .other "&(*_118).mode" => takeAs (e.lookup "_118") .patch .mode
  | .other "&((*_119) as variant bald_input_cache_patch::PatchMode::Gaps).copies" =>
    takeAs (e.lookup "_119") .mode .copies
  | .other "&((*_119) as variant bald_input_cache_patch::PatchMode::Gaps).zero_to" =>
    takeAs (e.lookup "_119") .mode .tail
  | .other "&(*_110).data" => takeAs (e.lookup "_110") .file .data
  | .other s => do
    if s.startsWith "&bald_output_patch_validate::validate_patch_plan::{promoted_const#14}" then return .subLabel
    if s.startsWith "&bald_output_patch_validate::validate_patch_plan::{promoted_const#5}" then return .destLabel
    if s.startsWith "&bald_output_patch_validate::validate_patch_plan::{promoted_const#17}" then return .addLabel
    if s.startsWith "&bald_output_patch_validate::validate_patch_plan::{promoted_const#7}" then return .srcLabel
    if s.startsWith "&bald_output_patch_validate::validate_patch_plan::{promoted_const#16}" then return .message
    e.lookup (← borrowed s)
  | .binary .gt a b => do
    guard (arg e a == some .slotEnd)
    takeAs (arg e b) .outputEnd .extendsPast
  | .binary .lt a b => do
    match ← arg e a, ← arg e b with
    | .first,.prevSrc => some .srcOverlap
    | .dest,.prevDst => some .dstOverlap
    | _,_ => none
  | .binary (.add .panic) a b => do
    match ← arg e a, ← arg e b with
    | .base,.dest => some .destStart
    | .base,.stop => some .destStop
    | _,_ => none
  | .construct ty id xs => do pack ty id (← xs.mapM (arg e))
  | .call name xs => do call name (← xs.mapM (arg e))
  | _ => none

def machine : Machine V := ⟨eval, fun v => match v with
  | .range | .reserved | .pushed | .allocated | .iterator | .step
  | .sub | .destEnd | .add | .srcEnd | .source | .copied | .issued => true
  | _ => false⟩

end LinkPatch.Validation.Gap
