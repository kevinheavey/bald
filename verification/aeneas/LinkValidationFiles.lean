import Control_bald_input_cache_patch
import LinkMutationMachine

/-! Rust PatchFile::outputs traverses the same section vector in order
and omits just the entries with no output. -/
namespace LinkPatch.Validation.Files
open Mutation Aeneas.Control.Data Control_bald_input_cache_patch

def outputs : Code := ⟨fn_outputs,data_fn_outputs⟩
def field : Code := ⟨fn_output,data_fn_output⟩

inductive V where
  | file | sections | slice | each | closure | selected | pair | row | output | reference
  deriving DecidableEq

def arg (e : Env V) : Arg → Option V
  | .move "_2.0" _ => takeAs (e.lookup "_2") .pair .row
  | .copy p _ | .move p _ => e.lookup p
  | _ => none

def eval (e : Env V) : Rhs → Option V
  | .use a => arg e a
  | .other "&(*_1).secs" => takeAs (e.lookup "_1") .file .sections
  | .other "&(*_3).output" => takeAs (e.lookup "_3") .row .output
  | .other s => do e.lookup (← borrowed s)
  | .construct ty none [] => do
    guard (ty.startsWith "bald_input_cache_patch::{bald_input_cache_patch::PatchFile}::outputs::{closure}<")
    return .closure
  | .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" [a] => takeAs (arg e a) .sections .slice
  | .call "core::slice::{[T]}::iter" [a] => takeAs (arg e a) .slice .each
  | .call "core::iter::traits::iterator::Iterator::filter_map" [a,b] => do
    guard (arg e a = some .each)
    takeAs (arg e b) .closure .selected
  | .call "core::option::{core::option::Option<T>}::as_ref" [a] => takeAs (arg e a) .output .reference
  | _ => none

def machine : Machine V := ⟨eval,fun _ => true⟩

def ready (c f : Code) : Option Unit := do
  let items ← machine.path c {env := [("_1",.file)]} 0 3 .ret
  items.check [("_0",.selected)] [.slice,.each,.selected]
  let entry ← machine.path f {env := [("_2",.pair)]} 0 1 .ret
  entry.check [("_0",.reference)] [.reference]

set_option maxRecDepth 32768 in
theorem decoded : ready outputs field = some () := by decide +kernel

end LinkPatch.Validation.Files
#print axioms LinkPatch.Validation.Files.decoded
