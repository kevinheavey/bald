import LinkMutationMachine

/-! The Linux stage_for_patch wrapper and stage use the same descriptor,
transaction and output mode on the lease, metadata and tracking paths.
Formatting an error is abstracted to constructing that error. -/
namespace LinkPatch.Mutation.Stage
open Aeneas.Control.Data

inductive V where
  | path | file | tx | mode | empty | peers | wrapper
  | linux | staging | lease | reason | reusable | uniquePath | untracked | unit
  | change | acquired | token | workingPath | working | renamed | ok
  | deref | same | verified | staged | released | location | tracked | direct
  | display | pair | one | shown | text | args | formatted | msg | denied
  | residual | fault
  deriving DecidableEq, Repr

def place (e : Env V) : String → Option V
  | "(_7 as variant core::result::Result::Err)._0" => takeAs (e.lookup "_7") .lease .reason
  | "(_49 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_49") .untracked .unit
  | "(_49 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_49") .untracked .residual
  | "(_57 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_57") .acquired .token
  | "(_57 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_57") .acquired .residual
  | "(_62 as variant core::option::Option::Some)._0" =>
    takeAs (e.lookup "_62") .workingPath .working
  | "(_71 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_71") .verified .unit
  | "(_71 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_71") .verified .residual
  | s => e.lookup s

def arg (e : Env V) : Arg → Option V
  | .copy s _ | .move s _ => place e s
  | .bool true => some .linux
  | .read "bald_output_io::stage_for_patch::{promoted_const}<'24, '25, '26>" _ => some .empty
  | _ => none

def call (name : String) (xs : List V) : Option V :=
  match name,xs with
  | "bald_output_io::stage",[.path,.file,.tx,.mode,.peers] => some .wrapper
  | "bald_output_stage::staging::{bald_output_stage::staging::Staging}::check_overwrite",[.staging,.file] => some .lease
  | "bald_output_io::reusable_in_place_among",[.path,.file,.mode,.peers] => some .reusable
  | "bald_output_io::{bald_output_io::OutputTransaction}::ensure_path_untracked",[.tx,.path] => some .uniquePath
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.uniquePath] => some .untracked
  | "bald_output_stage::cleanup::{bald_output_stage::cleanup::WorkingFileGuard}::new",[] => some .change
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.change] => some .acquired
  | "bald_output_stage::staging::{bald_output_stage::staging::Staging}::working_path",[.staging,.path] => some .workingPath
  | "std::fs::rename",[.path,.working] => some .renamed
  | "core::result::{core::result::Result<T, E>}::is_ok",[.renamed] => some .ok
  | "std::path::{impl core::ops::deref::Deref<std::path::Path> for std::path::PathBuf}::deref",[.working] => some .deref
  | "bald_output_io_files::check_moved",[.path,.deref,.file] => some .same
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.same] => some .verified
  | "bald_output_stage::staging::{bald_output_stage::staging::Staging}::stage",[.staging,.path,.deref] => some .staged
  | "core::mem::drop",[.token] => some .released
  | "bald_output_io::{bald_output_io::OutputTransaction}::track",[.tx,.path,.location,.file] => some .tracked
  | "bald_output_io::{bald_output_io::OutputTransaction}::track_opened",[.tx,.path,.file] => some .direct
  | "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual",[.residual] => some .fault
  | "std::path::{std::path::Path}::display",[.path] => some .display
  | "core::fmt::rt::{core::fmt::rt::Argument<'_0>}::new_display",[.display] | "core::fmt::rt::{core::fmt::rt::Argument<'_0>}::new_display",[.reason] => some .shown
  | "core::fmt::{core::fmt::Arguments<'a>}::new",[.text,.args] => some .formatted
  | "alloc::fmt::format",[.formatted] => some .text
  | "core::hint::must_use",[.text] => some .text
  | "anyhow::error::{anyhow::Error}::msg",[.text] => some .msg
  | _,_ => none

def eval (e : Env V) : Rhs → Option V
  | .use a => arg e a
  | .other "&(*_3).staging" => takeAs (e.lookup "_3") .tx .staging
  | .other "unsize_cast<&'31 [&'32 std::path::Path], 0usize>(move _10)" =>
    takeAs (e.lookup "_10") .empty .peers
  | .other "&(*_15.0)" => takeAs (e.lookup "_15") .pair .display
  | .other "&(*_15.1)" => takeAs (e.lookup "_15") .pair .reason
  | .other "&(*_38.0)" => takeAs (e.lookup "_38") .one .display
  | .other s => do e.lookup (← borrowed s)
  | .construct "bald_output_io::Location" (some 1) [x] => takeAs (arg e x) .working .location
  | .construct "core::result::Result<(), anyhow::Error>" (some 1) [x] =>
    takeAs (arg e x) .msg .denied
  | .construct _ none xs => do
    match ← xs.mapM (arg e) with
    | [.display] => some .one
    | [.display,.reason] => some .pair
    | _ => none
  | .array xs => do
    if xs.all (fun a => match a with | .int .u8 _ => true | _ => false) then return .text
    guard ((← xs.mapM (arg e)).all (· == .shown))
    return .args
  | .call name xs => do call name (← xs.mapM (arg e))
  | _ => none

def machine : Machine V := ⟨eval,fun v => match v with
  | .wrapper | .lease | .reusable | .uniquePath | .change | .workingPath
  | .renamed | .same | .staged | .released | .tracked | .direct => true
  | _ => false⟩

end LinkPatch.Mutation.Stage
