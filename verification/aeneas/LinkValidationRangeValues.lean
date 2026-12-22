import LinkMutationMachine

/-! Track which bound, starting offset and length Rust uses. Keep a
failed integer conversion distinct from an unplaced section. -/
namespace LinkPatch.Validation.Bounds
open Aeneas.Control.Data Mutation

inductive V where
  | maybe | base | size | tail | limit | label | message | why
  | convertedBase | convertedSize | convertedTail | gotBase | gotSize | gotTail
  | start | len | slack | width | stop | endOfSlot | endChecked | gotEnd | slotChecked | gotSlot
  | out | slot | found | absent | unplaced | placed | reserved | residual | error
  | sum | closureBound | filtered | checkedSum | sumArg | candidate | within
  deriving DecidableEq, Repr

def place (e : Env V) : String → Option V
  | "(_1 as variant core::option::Option::Some)._0" => takeAs (e.lookup "_1") .maybe .base
  | "(_7 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_7") .gotBase .start
  | "(_7 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_7") .gotBase .residual
  | "(_16 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_16") .gotSize .len
  | "(_16 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_16") .gotSize .residual
  | "(_25 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_25") .gotEnd .stop
  | "(_25 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_25") .gotEnd .residual
  | "(_5 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_5") .gotTail .slack
  | "(_5 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_5") .gotTail .residual
  | "(_14 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_14") .gotSlot .endOfSlot
  | "(_14 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_14") .gotSlot .residual
  | "_1.start" => takeAs (e.lookup "_1") .out .start
  | "_2.0" => takeAs (e.lookup "_2") .sumArg .candidate
  | "(*_3)" => takeAs (e.lookup "_3") .candidate .candidate
  | "(*_1._0)" => takeAs (e.lookup "_1") .closureBound .limit
  | p => e.lookup p

def arg (e : Env V) : Arg → Option V
  | .copy s _ | .move s _ => place e s
  | _ => none

def call (name : String) (xs : List V) : Option V :=
  match name,xs with
  | "core::num::{usize}::checked_add",[.start,.len] => some .sum
  | "core::option::{core::option::Option<T>}::filter",[.sum,.closureBound] => some .filtered
  | "anyhow::context::{impl anyhow::Context<T, !> for core::option::Option<T>}::with_context",[.filtered,.why] => some .checkedSum
  | "core::convert::num::ptr_try_from_impls::{impl core::convert::TryFrom<u64, core::num::error::TryFromIntError> for usize}::try_from",[.base] => some .convertedBase
  | "core::convert::num::ptr_try_from_impls::{impl core::convert::TryFrom<u64, core::num::error::TryFromIntError> for usize}::try_from",[.size] => some .convertedSize
  | "core::convert::num::ptr_try_from_impls::{impl core::convert::TryFrom<u64, core::num::error::TryFromIntError> for usize}::try_from",[.tail] => some .convertedTail
  | "core::result::{core::result::Result<T, E>}::map_err",[v,.message] => some v
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.convertedBase] => some .gotBase
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.convertedSize] => some .gotSize
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.convertedTail] => some .gotTail
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::len",[.out] => some .len
  | "core::cmp::impls::{impl core::cmp::Ord for usize}::max",[.len,.slack] => some .width
  | "bald_output_patch_validate::checked_end",[.start,.len,.limit,.label] => some .endChecked
  | "bald_output_patch_validate::checked_end",[.start,.width,.limit,.label] => some .slotChecked
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.slotChecked] => some .gotSlot
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.endChecked] => some .gotEnd
  | "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual",[.residual] => some .error
  | _,_ => none

def pack (ty : String) (id : Option Nat) (xs : List V) : Option V :=
  match ty,id,xs with
  | "bald_output_patch_validate::ValidatedRange",none,[.start,.stop] => some .out
  | "bald_output_patch_validate::ValidatedRange",none,[.start,.endOfSlot] => some .slot
  | _,none,[] => some .message
  | _,none,[.limit] => do
    guard (ty.startsWith "bald_output_patch_validate::checked_end::{closure}<")
    return .closureBound
  | _,none,[.label] => some .why
  | _,some 1,[.out] => some .found
  | _,some 0,[] => some .absent
  | _,some 0,[.absent] => some .unplaced
  | _,some 0,[.found] => some .placed
  | _,some 0,[.slot] => some .reserved
  | _,_,_ => none

def eval (e : Env V) : Rhs → Option V
  | .use x => arg e x
  | .other s => do
    if s.startsWith "&bald_output_patch_validate::section_" then return .label
    e.lookup (← borrowed s)
  | .binary .le a b => do
    guard (arg e a = some .candidate)
    takeAs (arg e b) .limit .within
  | .construct ty id xs => do pack ty id (← xs.mapM (arg e))
  | .call name xs => do call name (← xs.mapM (arg e))
  | _ => none

def machine : Machine V := ⟨eval,fun v => match v with
  | .sum | .filtered | .checkedSum | .width | .endChecked | .slotChecked => true
  | _ => false⟩

end LinkPatch.Validation.Bounds
