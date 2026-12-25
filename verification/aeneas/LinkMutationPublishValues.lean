import LinkMutationMachine

/-! Symbolic values on the FastVerdict::Patch arm. Keep the output
transaction, cache, path, image plan and returned dirty vector distinct
through both result combinators and the optional digest update. -/
namespace LinkPatch.Mutation.Publish
open Aeneas.Control.Data

inductive V where
  | par | cache | verdict | path | tx | mode | diagnostics | stats | timer
  | plan | output | read | beside | proved | patched | install | installed | error | discarded
  | dirtyArgs | ranges | keep | unitArgs | unit | publish | mapped
  | digest | digests | slice | noted | replay | warnings | messages | warningArgs | replayed
  | committed | loaded | files | predicate | measured | recent | hint | label | phase | ok | used
  | working | settled | failure | sink | message | shown | desc | format | text | written | none
  deriving DecidableEq, Repr

def place (e : Env V) : String → Option V
  | "(_3 as variant bald_fast_relink_plan::FastVerdict::Patch)._0" =>
    takeAs (e.lookup "_3") .verdict .plan
  | "(_67 as variant core::result::Result::Ok)._0" => takeAs (e.lookup "_67") .installed .ranges
  | "(_67 as variant core::result::Result::Err)._0" => takeAs (e.lookup "_67") .installed .failure
  | "(_90 as variant core::option::Option::Some)._0" => takeAs (e.lookup "_90") .digests .digest
  | "_1._0" => takeAs (e.lookup "_1") .keep .ranges
  | "(*_1._0)" => takeAs (e.lookup "_1") .install .cache
  | "_2.0" => do
    match ← e.lookup "_2" with
    | .dirtyArgs => some .ranges
    | .unitArgs => some .unit
    | _ => none
  | p => e.lookup p

def arg (e : Env V) : Arg → Option V
  | .copy s _ | .move s _ => place e s
  | _ => none

def call (name : String) (xs : List V) : Option V :=
  match name,xs with
  | "bald_input_cache_state::{bald_input_cache_state::CacheCommit<'link>}::read",[.cache] => some .read
  | "bald_input_cache_state::{bald_input_cache_state::CacheRead<'link>}::cache_path",[.read] => some .beside
  | "bald_output_patch::patch_output_beside",[.par,.path,.output,.tx,.mode,.beside,.proved] => some .patched
  | "core::result::{core::result::Result<T, E>}::and_then",[.patched,.install] => some .installed
  | "bald_output_io::{bald_output_io::OutputTransaction}::resolve",[.tx,.path] => some .working
  | "bald_input_cache_store::settle_written",[.cache,.working] => some .settled
  | "bald_output_io::{bald_output_io::OutputTransaction}::publish",[.tx,.par] => some .publish
  | "core::result::{core::result::Result<T, E>}::map",[.publish,.keep] => some .mapped
  | "core::result::{core::result::Result<T, E>}::is_err",[.installed] => some .error
  | "bald_output_io::{bald_output_io::OutputTransaction}::discard",[.tx,.path] => some .discarded
  | "bald_input_cache_state::output_digests",[.read] => some .digests
  | "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref",[.ranges] => some .slice
  | "bald_input_cache_io::output_digest::{bald_input_cache_io::output_digest::OutputDigests}::note_patched",[.digest,.par,.path,.slice] => some .noted
  | "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref",[.warnings] => some .messages
  | "bald_fast_relink::complete_fast_relink_mode::{impl core::ops::function::Fn<(&'_7 [alloc::string::String],), ()> for bald_fast_relink::complete_fast_relink_mode::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6>}::call",[.replay,.warningArgs] => some .replayed
  | "bald_fast_relink_commit::commit_patch",[.par,.cache,.plan] => some .committed
  | "bald_input_cache_state::{bald_input_cache_state::CacheRead<'link>}::loaded",[.read] => some .loaded
  | "core::option::{core::option::Option<T>}::is_some_and",[.loaded,.predicate] => some .measured
  | "bald_input_cache_state::set_recent_fast_relink_best_effort",[.cache,.recent] => some .hint
  | "bald_timing::{bald_timing::Timer}::phase",[.timer,.label] => some .phase
  | "std::io::stdio::stderr",[] => some .sink
  | "core::fmt::rt::{core::fmt::rt::Argument<'_0>}::new_display",[.failure] => some .shown
  | "core::fmt::{core::fmt::Arguments<'a>}::new",[.text,.desc] => some .format
  | "std::io::stdio::{impl core::io::write::Write for std::io::stdio::Stderr}::write_fmt",[.sink,.format] => some .written
  | _,_ => none

def closure (ty : String) (name : String) (v : V) : Option V := do
  guard (ty.startsWith ("bald_fast_relink::complete_fast_relink_mode::" ++ name ++ "<"))
  return v

def pack (ty : String) (variant : Option Nat) (xs : List V) : Option V :=
  match variant,xs with
  | none,[.diagnostics] => closure ty "{closure}" .replay
  | none,[.cache,.tx,.path,.par] => closure ty "{closure#2}" .install
  | none,[.ranges] => closure ty "{closure#2}::{closure}" .keep
  | none,[.cache] => closure ty "{closure#1}" .proved
  | none,[.files] => closure ty "{closure#3}" .predicate
  | none,[.messages] => some .warningArgs
  | none,[.failure] => some .message
  | none,[] => some .unit
  | some 0,[.unit] => some .ok
  | some 1,[.ok] => some .used
  | some 0,[] => some .none
  | _,_ => none

def eval (e : Env V) : Rhs → Option V
  | .use a => arg e a
  | .other "&(*_1._1)" => takeAs (e.lookup "_1") .install .tx
  | .other "&(*_1._2) with_metadata(read _1._2.metadata)" => takeAs (e.lookup "_1") .install .path
  | .other "&(*_1._3)" => takeAs (e.lookup "_1") .install .par
  | .other "&_61.output" => takeAs (e.lookup "_61") .plan .output
  | .other "&_61.cache.warnings" => takeAs (e.lookup "_61") .plan .warnings
  | .other "&_61.output.files" => takeAs (e.lookup "_61") .plan .files
  | .other "&(*_136.0)" => takeAs (e.lookup "_136") .message .failure
  | .other "&bald_fast_relink::complete_fast_relink_mode::{promoted_const#3} with_metadata(const 10usize)" =>
    some .label
  | .other s => do e.lookup (← borrowed s <|> unsized s)
  | .not x => takeAs (arg e x) .measured .recent
  | .construct ty variant xs => do pack ty variant (← xs.mapM (arg e))
  | .array xs => do
    if xs.all (fun a => match a with | .int .u8 _ => true | _ => false) then return .text
    guard ((← xs.mapM (arg e)) = [.shown])
    return .desc
  | .call name xs => do call name (← xs.mapM (arg e))
  | _ => none

def machine : Machine V := ⟨eval,fun v => match v with
  | .patched | .installed | .settled | .publish | .mapped | .discarded | .digests | .noted
  | .replayed | .committed | .hint | .phase | .written => true
  | _ => false⟩

end LinkPatch.Mutation.Publish
