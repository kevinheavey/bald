import LinkMutationValues

/-! The return from parallel_windows determines the Window arm.
A Gaps operation always iterates over its own validated copies. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control.Data

def call : String → List V → Option V
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedPatchPlan<'a>}::into_parts",[.validated] => some .pair
  | "alloc::vec::{alloc::vec::Vec<T>}::is_empty",[.operations] => some .empty
  | "core::option::{core::option::Option<T>}::is_none",[.buildId] => some .noId
  | "alloc::vec::{alloc::vec::Vec<T>}::new",[] => some .unchanged
  | "bald_output_spare::release",[.path,.location] => some .release
  | "bald_output_io::stage_for_patch",[.path,.file,.tx,.mode] => some .stage
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.stage] => some .staged
  | "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual",[.stageFailed] => some .failStage
  | "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref",[.operations] => some .slice
  | "core::slice::{[T]}::iter",[.slice] => some .windows
  | "core::iter::traits::iterator::Iterator::filter_map",[.windows,.filterFn] => some .filtered
  | "bald_output_patch_write::populate_writes",[.par,.map,.filtered] => some .populate
  | "memmap2::{impl core::ops::deref::DerefMut<[u8]> for memmap2::MmapMut}::deref_mut",[.map] => some .mutable
  | "bald_output_patch_windows::parallel_windows",[.par,.mutable,.slice] => some .handled
  | "alloc::vec::{alloc::vec::Vec<T>}::len",[.operations] => some .count
  | "alloc::vec::{alloc::vec::Vec<T>}::with_capacity",[.capacity] => some .dirty
  | "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter",[.operations] => some .iter
  | "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next",[.iter] => some .next
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedWindowPatch<'a>}::output",[.patch] => some .output
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedWindowPatch<'a>}::slot",[.patch] => some .slot
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::as_range",[.output] => some .interval
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::as_range",[.slot] => some .reserved
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::end",[.output] => some .stop
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::end",[.slot] => some .limit
  | "core::slice::index::{impl core::ops::index::IndexMut<I, Clause0_Output> for [T]}::index_mut",[.mutable,.interval] => some .indexed
  | "bald_output_patch_windows::copy_window",[.indexed,.patch] => some .copied
  | "bald_output_patch::{bald_output_patch::PatchImage<'a>}::commit::{impl core::ops::function::Fn<(&'_7 mut [u8], usize, usize), ()> for bald_output_patch::{bald_output_patch::PatchImage<'a>}::commit::{closure#1}<'a, '_1, '_2, '_3, '_4, '_5, '_6>}::call",[.fillFn,.fillArgs] => some .refill
  | "alloc::vec::{impl core::iter::traits::collect::Extend<T> for alloc::vec::Vec<T>}::extend",[.dirty,.pairOfRanges] => some .extend
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedGapsPatch<'a>}::copies",[.gaps] => some .copies
  | "core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a [T]}::into_iter",[.copies] => some .cursor
  | "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next",[.cursor] => some .item
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedCopy<'a>}::output",[.segment] => some .target
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::as_range",[.target] => some .bounds
  | "core::slice::index::{impl core::ops::index::IndexMut<I, Clause0_Output> for [T]}::index_mut",[.mutable,.bounds] => some .chunk
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedCopy<'a>}::input",[.segment] => some .source
  | "bald_output_bytes::copy_streaming",[.chunk,.source] => some .streamed
  | "alloc::vec::{alloc::vec::Vec<T>}::push",[.dirty,.bounds] => some .noted
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedGapsPatch<'a>}::output",[.gaps] => some .output
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedGapsPatch<'a>}::slot",[.gaps] => some .slot
  | "core::mem::drop",[.map] => some .closed
  | "std::fs::{std::fs::FileTimes}::new",[] => some .times
  | "std::time::{std::time::SystemTime}::now",[] => some .now
  | "std::fs::{std::fs::FileTimes}::set_modified",[.times,.now] => some .modified
  | "std::fs::{std::fs::File}::set_times",[.file,.modified] => some .timestamp
  | "anyhow::context::{impl anyhow::Context<T, E> for core::result::Result<T, E>}::with_context",[.timestamp,.message] => some .contextual
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",[.contextual] => some .stamped
  | "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual",[.stampFailed] => some .failStamp
  | _,_ => none

def eval (e : Env V) : Rhs → Option V
  | .use a => arg e a
  | .other "&((*_73) as variant bald_output_patch_validate::ValidatedPatchOperation::Window)._0" =>
    takeAs (e.lookup "_73") .op .patch
  | .other "&((*_73) as variant bald_output_patch_validate::ValidatedPatchOperation::Gaps)._0" =>
    takeAs (e.lookup "_73") .op .gaps
  | .other s => do e.lookup (← borrowed s)
  | .binary (.mul .panic) a (.int .usize 2) => takeAs (arg e a) .count .twice
  | .binary (.add .panic) a (.int .usize 1) => takeAs (arg e a) .twice .capacity
  | .binary .le a b => do
    guard (arg e a = some .limit)
    takeAs (arg e b) .stop .noSlack
  | .construct ty id fields => do pack ty id (← fields.mapM (arg e))
  | .array xs => do
    guard ((← xs.mapM (arg e)) = [.interval,.reserved])
    return .pairOfRanges
  | .call name xs => do call name (← xs.mapM (arg e))
  | _ => none

def record : V → Bool
  | .release | .stage | .populate | .handled | .dirty | .iter | .next
  | .cursor | .item | .streamed | .noted
  | .copied | .refill | .extend | .closed | .timestamp => true
  | _ => false

def machine : Machine V := ⟨eval,record⟩

end LinkPatch.Mutation.Commit
