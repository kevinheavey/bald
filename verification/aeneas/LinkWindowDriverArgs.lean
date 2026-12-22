import Control_bald_output_patch_windows

/-! Typed data-flow vocabulary for both loops and the four closures in
`parallel_windows`. A value can be constructed only from its indicated
operands. Keep the piece and remaining borrow, the current and next
cursor, and the two neighbors distinct even though their types coincide. -/
namespace LinkPatch.Driver
open Aeneas.Control.Data

inductive Value where
  | par | output | ops | count | small | thread | outside | workers | tooFew (min : Nat)
  | zero | one | two | flag (value : Bool)
  | active | activeLen | it | next | op | patch | slot | slotEnd | span | stop | capacity
  | slack | past | windows | holes | holeFn | lengths | hidden | len | copied | total | empty
  | enqueue | enough | keyFn | sort | pairs | overlapFn | overlap
  | pieces | iter | item | remaining | cursor | range | lo | hi
  | cut | part | tail | pair | save | jobs | workerFn | launched
  | holeArg | hole | left | right | width
  | keyArg | indirect | key
  | pairArg | neighbors | earlier | later | first | second | earlierEnd | laterRange | laterStart | conflict
  | jobArg | job | slice | contribution | write
  deriving DecidableEq, Repr

abbrev Env := List (String × Value)

def deriveFrom (v : Option Value) (expect result : Value) := do
  guard ((← v) = expect)
  return result

def place (e : Env) : String → Option Value
  | "(_19 as variant core::option::Option::Some)._0" => deriveFrom (e.lookup "_19") .next .op
  | "(_80 as variant core::option::Option::Some)._0" => deriveFrom (e.lookup "_80") .item .patch
  | "_84.start" => deriveFrom (e.lookup "_84") .range .lo
  | "_84.end" => deriveFrom (e.lookup "_84") .range .hi
  | "_89.0" => deriveFrom (e.lookup "_89") .cut .part
  | "_89.1" => deriveFrom (e.lookup "_89") .cut .tail
  | "_2.0" => do
    match ← e.lookup "_2" with
    | .jobArg => return .job
    | .holeArg => return .hole
    | .keyArg => return .indirect
    | .pairArg => return .neighbors
    | _ => none
  | "_3.start" => deriveFrom (e.lookup "_3") .hole .left
  | "_3.end" => deriveFrom (e.lookup "_3") .hole .right
  | "_4.start" => deriveFrom (e.lookup "_4") .range .key
  | "_9.start" => deriveFrom (e.lookup "_9") .laterRange .laterStart
  | "_3.0" => deriveFrom (e.lookup "_3") .job .slice
  | "_3.1" => deriveFrom (e.lookup "_3") .job .contribution
  | s => e.lookup s

def borrow (e : Env) : String → Option Value
  | "&((*_22) as variant bald_output_patch_validate::ValidatedPatchOperation::Window)._0" =>
    deriveFrom (e.lookup "_22") .op .patch
  | "&(*(*_3))" => deriveFrom (e.lookup "_3") .indirect .patch
  | "&(*(*_3)[copy _7])" => do
    guard (e.lookup "_3" = some .neighbors)
    deriveFrom (e.lookup "_7") .zero .earlier
  | "&(*(*_3)[copy _12])" => do
    guard (e.lookup "_3" = some .neighbors)
    deriveFrom (e.lookup "_12") .one .later
  | "&_9" => e.lookup "_9"
  | "&_12" => e.lookup "_12"
  | "&mut _12" => e.lookup "_12"
  | "&mut _18" => e.lookup "_18"
  | "&mut _79" => e.lookup "_79"
  | "&two-phase-mut _12" => e.lookup "_12"
  | "&two-phase-mut _67" => e.lookup "_67"
  | "&two-phase-mut _72" => e.lookup "_72"
  | "&(*_1)" => e.lookup "_1"
  | "&(*_5)" => e.lookup "_5"
  | "&(*_23)" => e.lookup "_23"
  | "&(*_83)" => e.lookup "_83"
  | "&two-phase-mut (*_21)" => e.lookup "_21"
  | "&two-phase-mut (*_82)" => e.lookup "_82"
  | "&(*_2) with_metadata(read _2.metadata)" => e.lookup "_2"
  | "&(*_3) with_metadata(read _3.metadata)" => e.lookup "_3"
  | "&(*_69) with_metadata(read _69.metadata)" => e.lookup "_69"
  | "&mut (*_88) with_metadata(read _88.metadata)" => e.lookup "_88"
  | "&two-phase-mut (*_62) with_metadata(read _62.metadata)" => e.lookup "_62"
  | "&two-phase-mut (*_75) with_metadata(read _75.metadata)" => e.lookup "_75"
  | "&two-phase-mut (*_4) with_metadata(read _4.metadata)" => e.lookup "_4"
  | _ => none

def arg (e : Env) : Arg → Option Value
  | .copy s _ | .move s _ => place e s
  | .int .usize 0 => some .zero
  | .int .usize 1 => some .one
  | .int .usize 2 => some .two
  | .bool b => some (.flag b)
  | _ => none

def call : String → List Value → Option Value
  | "core::slice::{[T]}::len", [.ops] => some .count
  | "core::slice::{[T]}::len", [.output] => some .capacity
  | "rayon_core::thread_pool::current_thread_index", [] => some .thread
  | "core::option::{core::option::Option<T>}::is_none", [.thread] => some .outside
  | "rayon_core::current_num_threads", [] => some .workers
  | "alloc::vec::{alloc::vec::Vec<T>}::with_capacity", [.count] => some .active
  | "core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a [T]}::into_iter",
      [.ops] => some .it
  | "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next",
      [.it] => some .next
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedWindowPatch<'a>}::slot",
      [.patch] => some .slot
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedWindowPatch<'a>}::output",
      [.patch] => some .span
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedWindowPatch<'a>}::output",
      [.earlier] => some .first
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedWindowPatch<'a>}::output",
      [.later] => some .second
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::end", [.slot] => some .slotEnd
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::end", [.span] => some .stop
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::end", [.first] => some .earlierEnd
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::as_range", [.second] => some .laterRange
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::len", [.span] => some .len
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::is_empty", [.span] => some .empty
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedWindowPatch<'a>}::relative_windows",
      [.patch] => some .windows
  | "bald_input_patch_spans::union::{bald_input_patch_spans::union::WindowView<'_0>}::iter",
      [.windows] => some .holes
  | "core::iter::traits::iterator::Iterator::map", [.holes,.holeFn] => some .lengths
  | "core::iter::traits::iterator::Iterator::sum", [.lengths] => some .hidden
  | "bald_output_patch_windows::copy_total", [.copied,.len,.hidden] => some .total
  | "alloc::vec::{alloc::vec::Vec<T>}::push", [.active,.patch] => some .enqueue
  | "alloc::vec::{alloc::vec::Vec<T>}::len", [.active] => some .activeLen
  | "bald_output_patch_windows::enough_work", [.activeLen,.copied] => some .enough
  | "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut", [.active] =>
    some .active
  | "core::slice::{[T]}::sort_unstable_by_key", [.active,.keyFn] => some .sort
  | "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref", [.active] => some .active
  | "core::slice::{[T]}::windows", [.active,.two] => some .pairs
  | "core::iter::traits::iterator::Iterator::any", [.pairs,.overlapFn] => some .overlap
  | "alloc::vec::{alloc::vec::Vec<T>}::with_capacity", [.activeLen] => some .pieces
  | "alloc::vec::{impl core::iter::traits::collect::IntoIterator<T, alloc::vec::into_iter::IntoIter<T, A>> for alloc::vec::Vec<T>}::into_iter",
      [.active] => some .iter
  | "alloc::vec::into_iter::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::into_iter::IntoIter<T, A>}::next",
      [.iter] => some .item
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedRange}::as_range", [.span] => some .range
  | "bald_output_patch_windows::split_piece", [.remaining,.cursor,.lo,.hi] => some .cut
  | "alloc::vec::{alloc::vec::Vec<T>}::push", [.pieces,.pair] => some .save
  | "bald_par::{bald_par::Par}::into_iter", [.par,.pieces] => some .jobs
  | "rayon::iter::ParallelIterator::for_each", [.jobs,.workerFn] => some .launched
  | "bald_output_patch_windows::copy_window", [.slice,.contribution] => some .write
  | _,_ => none

end LinkPatch.Driver
