import LinkMutationMachine

/-! Operand tracking for the patch entry point, the shared mapping and
its validator. A validation result is bound to this map and this plan. -/
namespace LinkPatch.Mutation.Open
open Aeneas.Control.Data

inductive V where
  | par | path | plan | tx | mode | cache | proved | open | opened | patched
  | options | read | write | yes | descriptor | message | contextual | fileTry | file
  | mapping | mapTry | map | slice | ranges | layoutTry | pair | arch | exec
  | checked | validatedTry | validated | lld | image | success | failure | residual
  deriving DecidableEq, Repr

def place (e : Env V) : String → Option V
  | "(_9 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_9") .opened .image
  | "(_9 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_9") .opened .residual
  | "(_4 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_4") .fileTry .file
  | "(_4 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_4") .fileTry .residual
  | "(_20 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_20") .mapTry .map
  | "(_20 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_20") .mapTry .residual
  | "(_29 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_29") .layoutTry .pair
  | "(_29 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_29") .layoutTry .residual
  | "(_39 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_39") .validatedTry .validated
  | "(_39 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_39") .validatedTry .residual
  | "_28.0" => takeAs (e.lookup "_28") .pair .arch
  | "_28.1" => takeAs (e.lookup "_28") .pair .exec
  | "(*_2).lld" => takeAs (e.lookup "_2") .plan .lld
  | p => e.lookup p

def arg (e : Env V) : Arg → Option V
  | .copy s _ | .move s _ => place e s
  | .bool true => some .yes
  | _ => none

def call (name : String) (xs : List V) : Option V :=
  match name,xs with
  | "bald_output_patch::{bald_output_patch::PatchImage<'a>}::open",[.path,.plan] => some .open
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.open] => some .opened
  | "bald_output_patch::{bald_output_patch::PatchImage<'a>}::commit",[.image,.par,.tx,.mode,.cache,.proved] => some .patched
  | "std::fs::{std::fs::OpenOptions}::new",[] => some .options
  | "std::fs::{std::fs::OpenOptions}::read",[.options,.yes] => some .read
  | "std::fs::{std::fs::OpenOptions}::write",[.read,.yes] => some .write
  | "std::fs::{std::fs::OpenOptions}::open",[.write,.path] => some .descriptor
  | "anyhow::context::{impl anyhow::Context<T, E> for core::result::Result<T, E>}::with_context",[.descriptor,.message] => some .contextual
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.contextual] => some .fileTry
  | "memmap2::{memmap2::MmapMut}::map_mut",[.file] => some .mapping
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.mapping] => some .mapTry
  | "memmap2::{impl core::ops::deref::Deref<[u8]> for memmap2::MmapMut}::deref",[.map] => some .slice
  | "bald_output_patch_validate::patched_exec_ranges",[.slice] => some .ranges
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.ranges] => some .layoutTry
  | "bald_output_patch_validate::validate_patch_plan",[.slice,.plan] => some .checked
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.checked] => some .validatedTry
  | "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual",[.residual] => some .failure
  | _,_ => none

def eval (e : Env V) : Rhs → Option V
  | .use a => arg e a
  | .other s => do e.lookup (← borrowed s <|> unsized s)
  | .construct "bald_output_patch::PatchImage<'a>" none xs => do
    guard ((← xs.mapM (arg e)) = [.path,.file,.map,.arch,.exec,.validated,.lld])
    return .image
  | .construct ty (some 0) [x] => do
    guard (ty.startsWith "core::result::Result<bald_output_patch::PatchImage<")
    takeAs (arg e x) .image .success
  | .construct ty none [x] => do
    guard (ty.startsWith "bald_output_patch::{bald_output_patch::PatchImage<'a>}::open::{closure}<")
    takeAs (arg e x) .path .message
  | .call name xs => do call name (← xs.mapM (arg e))
  | _ => none

def machine : Machine V := ⟨eval,fun v => match v with
  | .open | .patched | .descriptor | .mapping | .ranges | .checked => true
  | _ => false⟩

end LinkPatch.Mutation.Open
