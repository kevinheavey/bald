import Control_bald_input_patch_compare

/-! Recover the ranges from the two iterator loops after successful
same-size slice lookup. The two sides must both use cursor..start.
The suffix in the boolean scan uses cursor.., and the bounded scan
adds a sentinel window at the very end instead. -/
namespace LinkPatch.Comparison
open Aeneas.Control.Data

inductive Term where
  | input | prior | windows | size | cursor | start | stop | advanced
  | zero | table | first | record | bounds | more | range | tail
  | inputGap | outputGap | inputTail | outputTail | equal | suffix | mismatch
  | sentinel | extra | chain | copies | count | entry | pushed | fallback | kept
  | limit (n : Nat)
  deriving DecidableEq, Repr

abbrev Env := List (String × Term)

def borrow (e : Env) (s : String) : Option Term :=
  e.findSome? fun (k,v) =>
    if s == "&" ++ k || s == "&mut " ++ k || s == "&two-phase-mut " ++ k ||
        s == "&two-phase-mut (*" ++ k ++ ")" ||
        s == "&(*" ++ k ++ ") with_metadata(read " ++ k ++ ".metadata)"
    then some v else none

def place (e : Env) (p : String) : Option Term := do
  for k in ["_46","_70"] do
    if p == "(" ++ k ++ " as variant core::option::Option::Some)._0" then
      guard (e.lookup k = some .first)
      return .record
  for k in ["_49","_73"] do
    if p == k ++ ".start" || p == k ++ ".end" then
      guard (e.lookup k = some .record)
      return if p == k ++ ".start" then .start else .stop
  for k in ["_52","_76"] do
    if p == k ++ ".0" || p == k ++ ".1" then
      guard (e.lookup k = some .bounds)
      return if p == k ++ ".0" then .start else .stop
  e.lookup p

def arg (e : Env) : Arg → Option Term
  | .copy p _ | .move p _ => place e p
  | .int .usize 0 => some .zero
  | .bool false => some .mismatch
  | _ => none

def call : String → List Term → Option Term
  | "bald_input_patch_spans::union::{bald_input_patch_spans::union::WindowView<'_0>}::iter",
      [.windows] => some .table
  | "core::iter::traits::iterator::Iterator::chain", [.table,.extra] => some .chain
  | "core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, I> for I}::into_iter",
      [v] => if v == .table || v == .chain then some v else none
  | "core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::next",
      [.table] => some .first
  | "core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::next",
      [.chain] => some .first
  | "core::slice::index::{impl core::ops::index::Index<I, Clause0_Output> for [T]}::index",
      [b,r] => match b,r with
        | .input,.range => some .inputGap
        | .prior,.range => some .outputGap
        | .input,.tail => some .inputTail
        | .prior,.tail => some .outputTail
        | _,_ => none
  | "bald_input_patch_compare::equal_gap", [.inputGap,.outputGap] => some .equal
  | "core::slice::cmp::{impl core::cmp::PartialEq<[U]> for [T]}::eq",
      [.inputTail,.outputTail] => some .suffix
  | "alloc::vec::{alloc::vec::Vec<T>}::new", [] => some .copies
  | "alloc::vec::{alloc::vec::Vec<T>}::len", [.copies] => some .count
  | "alloc::vec::{alloc::vec::Vec<T>}::push", [.copies,.entry] => some .pushed
  | "core::cmp::impls::{impl core::cmp::Ord for usize}::max",
      [.cursor,.stop] => some .advanced
  | _,_ => none

def constructor : String → Option Nat → List Term → Option Term
  | "()<usize, usize>", none, [.start,.stop] => some .bounds
  | "core::ops::range::Range<usize>", none, [.cursor,.start] => some .range
  | "core::ops::range::RangeFrom<usize>", none, [.cursor] => some .tail
  | "bald_input_patch_spans::PatchWindow", none, [.size,.size] => some .sentinel
  | "bald_input_patch_spans::GapCopy", none, [.cursor,.start,.cursor] => some .entry
  | "core::option::Option<alloc::vec::Vec<bald_input_patch_spans::GapCopy>>",
      some 0, [] => some .fallback
  | "core::option::Option<alloc::vec::Vec<bald_input_patch_spans::GapCopy>>",
      some 1, [.copies] => some .kept
  | _,_,_ => none

def rhs (e : Env) : Rhs → Option Term
  | .use a => arg e a
  | .other text => borrow e text
  | .binary .gt a b => do
    guard (arg e a = some .start ∧ arg e b = some .cursor)
    return .more
  | .binary .eq a (.int .usize n) => do
    guard (arg e a = some .count ∧ 0 ≤ n)
    return .limit n.toNat
  | .array [a] => do
    guard (arg e a = some .sentinel)
    return .extra
  | .construct ty i args => do constructor ty i (← args.mapM (arg e))
  | .call name args => do call name (← args.mapM (arg e))
  | _ => none

end LinkPatch.Comparison
