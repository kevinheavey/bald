import Control_bald_output_patch_windows

/-! Symbolic data flow for the successful-length branch of Rust
`copy_window`. Track each bound of each slice through its copies, moves,
reborrows and indexing calls. Unknown operands fail closed. The primitive
copy and the iterator are the boundaries of this translation. -/
namespace LinkPatch.Extracted
open Aeneas.Control.Data

inductive Bound where
  | zero | cursor | first | stop | size
  deriving DecidableEq, Repr

structure Span where
  lo : Bound
  hi : Bound
  deriving DecidableEq, Repr

inductive Value where
  | out | patch | input | windows | iter | step | window | unit
  | num (x : Bound)
  | less (x y : Bound)
  | range (span : Span)
  | dst (span : Span)
  | src (span : Span)
  | copy (dst src : Span)
  deriving DecidableEq, Repr

abbrev Env := List (String × Value)

def args : Env := [("_1",.out),("_2",.patch)]

-- These are place spellings in the Charon projection. A borrow
-- retains the value of its referent, including the entire span.
def borrow (e : Env) (text : String) : Option Value :=
  e.findSome? fun (p,v) =>
    if text == "&mut " ++ p || text == "&two-phase-mut (*" ++ p ++ ")" ||
       text == "&(*" ++ p ++ ")" then some v else
    let body := "(*" ++ p ++ ") with_metadata(read " ++ p ++ ".metadata)"
    if text == "&" ++ body || text == "&mut " ++ body || text == "&two-phase-mut " ++ body
    then some v else none

def place (e : Env) : String → Option Value
  | "(_29 as variant core::option::Option::Some)._0" => do
    let .step ← e.lookup "_29" | none
    return .window
  | "_32.start" => do
    let .window ← e.lookup "_32" | none
    return .num .first
  | "_32.end" => do
    let .window ← e.lookup "_32" | none
    return .num .stop
  | p => e.lookup p

def arg (e : Env) : Arg → Option Value
  | .copy p _ | .move p _ => place e p
  | .int .usize 0 => some (.num .zero)
  | _ => none

def call : String → List Value → Option Value
  | "core::slice::{[T]}::len", [.out] => some (.num .size)
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedWindowPatch<'a>}::input",
      [.patch] => some .input
  | "bald_output_patch_validate::{bald_output_patch_validate::ValidatedWindowPatch<'a>}::relative_windows",
      [.patch] => some .windows
  | "bald_input_patch_spans::union::{bald_input_patch_spans::union::WindowView<'_0>}::iter",
      [.windows] => some .iter
  | "core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, I> for I}::into_iter",
      [.iter] => some .iter
  | "core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::next",
      [.iter] => some .step
  | "core::slice::index::{impl core::ops::index::Index<I, Clause0_Output> for [T]}::index",
      [.input,.range s] => some (.src s)
  | "core::slice::index::{impl core::ops::index::IndexMut<I, Clause0_Output> for [T]}::index_mut",
      [.out,.range s] => some (.dst s)
  | "bald_output_patch_windows::copy_gap", [.dst d,.src s] => some (.copy d s)
  | _,_ => none

def rhs (e : Env) : Rhs → Option Value
  | .use a => arg e a
  | .other text => borrow e text
  | .binary .lt a b => do
    let .num x ← arg e a | none
    let .num y ← arg e b | none
    return .less x y
  | .construct "()" none [] => some .unit
  | .construct "core::ops::range::Range<usize>" none [a,b] => do
    let .num x ← arg e a | none
    let .num y ← arg e b | none
    return .range ⟨x,y⟩
  | .construct "core::ops::range::RangeFrom<usize>" none [a] => do
    let .num x ← arg e a | none
    return .range ⟨x,.size⟩
  | .call callee xs => do call callee (← xs.mapM (arg e))
  | _ => none

structure Symbols where
  env : Env
  copies : List (Span × Span) := []

def step (s : Symbols) (w : Write) : Option Symbols := do
  let v ← rhs s.env w.value
  let copies := match v with
    | .copy dst src => s.copies ++ [(dst,src)]
    | _ => s.copies
  return ⟨(w.place,v)::s.env,copies⟩

end LinkPatch.Extracted
