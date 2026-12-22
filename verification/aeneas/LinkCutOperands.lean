import Control_bald_input_patch_spans

/-! Symbolic operands of the two loops in gap_copies. In particular
the pushed destination must be the checked subtraction of the spent
byte count from the *input* cursor. Casts widen the two u32 fields
of the next deletion separately. -/
namespace LinkPatch.Relax.Extracted
open Aeneas.Control.Data

inductive Coordinate where
  | first | limit | shifted
  deriving DecidableEq

structure Build where
  start : Coordinate
  stop : Coordinate
  dest : Coordinate
  deriving DecidableEq

inductive Value where
  | zero | one | zeros | len | windows | cuts | width | capacity
  | table | last | sentinel | chain | item | window | start | stop
  | pos | gone | next | prev | vec | entry (fields : Build) | pushed (fields : Build)
  | append | kept | failed
  | unordered | inverted | past | gap | subtract | sub | dest
  | found | offset32 | count32 | offset | count | later | room
  | add | plus | limit | overlap | outside | empty | advanced | increment
  | failure
  deriving DecidableEq

abbrev Env := List (String × Value)

private def project (e : Env) (k : String) (expected result : Value) : Option Value := do
  guard (e.lookup k = some expected)
  return result

def operand (e : Env) : Arg → Option Value
  | .int .usize 0 | .int .u32 0 => some .zero
  | .int .usize 1 => some .one
  | .copy k _ | .move k _ => match k with
    | "_12.0" | "_12.1" | "_12.2" => project e "_12" .zeros .zero
    | "(_23 as variant core::option::Option::Some)._0" => project e "_23" .item .window
    | "(*_26).start" => project e "_26" .window .start
    | "(*_26).end" => project e "_26" .window .stop
    | "(_45 as variant core::ops::control_flow::ControlFlow::Continue)._0" => project e "_45" .sub .dest
    | "(_45 as variant core::ops::control_flow::ControlFlow::Break)._0" => project e "_45" .sub .failure
    | "(*(_53 as variant core::option::Option::Some)._0).0" => project e "_53" .found .offset32
    | "(*(_53 as variant core::option::Option::Some)._0).1" => project e "_53" .found .count32
    | "(_67 as variant core::ops::control_flow::ControlFlow::Continue)._0" => project e "_67" .plus .limit
    | "(_67 as variant core::ops::control_flow::ControlFlow::Break)._0" => project e "_67" .plus .failure
    | _ => e.lookup k
  | _ => none

private def call : String → List Value → Option Value
  | "core::slice::{[T]}::len", [.windows] => some .width
  | "alloc::vec::{alloc::vec::Vec<T>}::with_capacity", [.capacity] => some .vec
  | "core::slice::{[T]}::iter", [.windows] => some .table
  | "core::iter::traits::iterator::Iterator::chain", [.table,.sentinel] => some .chain
  | "core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, I> for I}::into_iter",
    [.chain] => some .chain
  | "core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::next",
    [.chain] => some .item
  | "core::num::{usize}::checked_sub", [.pos,.gone] => some .subtract
  | "core::num::{usize}::checked_add", [.offset,.count] => some .add
  | "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch",
      [.subtract] => some .sub
  | "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch",
      [.add] => some .plus
  | "core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual",
      [.failure] => some .failed
  | "alloc::vec::{alloc::vec::Vec<T>}::push", [.vec,.entry fields] => some (.pushed fields)
  | "core::slice::{[T]}::get", [.cuts,.next] => some .found
  | _,_ => none

private def coord : Value → Option Coordinate
  | .pos => some .first
  | .start => some .limit
  | .dest => some .shifted
  | _ => none

private def build : String → Option Nat → List Value → Option Value
  | "()<usize, usize, usize>", none, [.zero,.zero,.zero] => some .zeros
  | "bald_input_patch_spans::PatchWindow", none, [.len,.len] => some .last
  | "bald_input_patch_spans::GapCopy", none, [x,y,z] => do
    return .entry ⟨← coord x,← coord y,← coord z⟩
  | "core::option::Option<alloc::vec::Vec<bald_input_patch_spans::GapCopy>>", some 0, [] => some .failed
  | "core::option::Option<alloc::vec::Vec<bald_input_patch_spans::GapCopy>>", some 1, [.vec] => some .kept
  | _,_,_ => none

def evaluate (e : Env) : Rhs → Option Value
  | .use a => operand e a
  | .other "&(*_1) with_metadata(read _1.metadata)" => e.lookup "_1"
  | .other "&(*_2) with_metadata(read _2.metadata)" => e.lookup "_2"
  | .other "&_19" => e.lookup "_19"
  | .other "&mut _22" => e.lookup "_22"
  | .other "&two-phase-mut (*_25)" => e.lookup "_25"
  | .other "&two-phase-mut _4" => e.lookup "_4"
  | .cast .usize (.move k .u32) => match e.lookup k with
    | some .offset32 => some .offset
    | some .count32 => some .count
    | _ => none
  | .binary op a b => do
    match op,← operand e a,← operand e b with
    | .add .panic,.width,.one => return .capacity
    | .lt,.start,.pos => return .unordered
    | .gt,.start,.stop => return .inverted
    | .gt,.stop,.len => return .past
    | .gt,.start,.pos => return .gap
    | .ge,.offset,.stop => return .later
    | .lt,.stop,.len => return .room
    | .lt,.offset,.prev => return .overlap
    | .gt,.limit,.stop => return .outside
    | .eq,.count32,.zero => return .empty
    | .add .panic,.gone,.count => return .advanced
    | .add .panic,.next,.one => return .increment
    | _,_,_ => none
  | .array [a] => do
    guard (operand e a = some .last)
    return .sentinel
  | .construct ty i args => do build ty i (← args.mapM (operand e))
  | .call name args => do call name (← args.mapM (operand e))
  | _ => none

end LinkPatch.Relax.Extracted
