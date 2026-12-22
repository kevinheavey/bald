import LinkMutationMachine

/-! The closures of build_patch_file. Check the captured operands at
the call sites independently of their use here. The manifest restricts
the two promoted equality operands to their Rust source expressions. -/
namespace LinkPatch.Builder.Callbacks
open Mutation Aeneas.Control.Data

inductive V where
  | policy | aggregate | blob | index | id | check | byOutput | grouped | useOutput | useAggregate
  | compare | windows | view | section | data | bytes | jobs | atJob | deletions | atCuts | old | answer
  | tables | targets | target | isRel | sym | eh | someId | isSym | isFrame
  | rela | symbols | frames | relas | symtab | unwind | ordinary
  | refresh | newHash | previous | oldRef | oldHash | different | newWindow | differentWindow
  | position | base | relative | absolute | save | offset | secNote | windowNote
  deriving DecidableEq

def capture (e : Env V) (s : String) : Option V := do
  match ← e.lookup "_1",s with
  | .policy,"&(*(*_1)._0)" | .aggregate,"&(*(*_1)._0)" => some .blob
  | .compare,"&(*_1._0)" => some .windows
  | .compare,"&(*_1._1)" => some .section
  | .compare,"&(*_1._2)" => some .data
  | .compare,"&(*_1._3)" => some .jobs
  | .compare,"&(*_1._4)" => some .deletions
  | .compare,"&(*_1._5)" => some .id
  | .compare,"&(*_1._6) with_metadata(read _1._6.metadata)" => some .old
  | .tables,"&(*_1._0)" => some .targets
  | .tables,"(*_1._1)" => some .index
  | .tables,"(*_1._2)" => some .id
  | .tables,"&(*_1._3)" => some .sym
  | .tables,"&(*_1._4)" => some .eh
  | .refresh,"&(*_1._1)" => some .previous
  | .refresh,"(*_1._2)" => some .index
  | .refresh,"(*_1._0).sechash" | .save,"(*_1._0).sechash" => some .newHash
  | .refresh,"(*_1._0).winhash" | .save,"(*_1._0).winhash" => some .newWindow
  | .position,"(*_1._0)" => some .base
  | _,_ => none

def arg (e : Env V) : Arg → Option V
  | .read s _ => do
    if s.startsWith "bald_input_cache_patch::build_patch_file::{closure}::{promoted_const}<" then
      return .byOutput
    guard (s.startsWith "bald_input_cache_patch::build_patch_file::{closure#1}::{promoted_const}<")
    return .grouped
  | .move "_2.0" _ => e.lookup "_2"
  | .copy "(*_6)" .u64 => takeAs (e.lookup "_6") .oldRef .oldHash
  | .copy p _ | .move p _ => e.lookup p <|> capture e p
  | _ => none

def call (name : String) (vs : List V) : Option V :=
  match name,vs with
  | "bald_input_types::{bald_input_types::SectionId}::from_usize_unchecked",[.index] => some .id
  | "bald_input_cache_fingerprint::{bald_input_cache_fingerprint::PatchBlobView<'_0>}::check",[.blob,.id] => some .check
  | "bald_input_fingerprint::{impl core::cmp::PartialEq<bald_input_fingerprint::SectionCheck> for bald_input_fingerprint::SectionCheck}::eq",[.check,.byOutput] => some .useOutput
  | "bald_input_fingerprint::{impl core::cmp::PartialEq<bald_input_fingerprint::SectionCheck> for bald_input_fingerprint::SectionCheck}::eq",[.check,.grouped] => some .useAggregate
  | "bald_input_patch_spans::union::{bald_input_patch_spans::union::WindowUnion}::view",[.windows] => some .view
  | "bald_input_patch_bytes::{impl core::ops::deref::Deref<[u8]> for bald_input_patch_bytes::InputBytes}::deref",[.data] => some .bytes
  | "std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get",[.jobs,.id] => some .atJob
  | "std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get",[.deletions,.id] => some .atCuts
  | "bald_input_patch_compare::compare_output",[.view,.section,.bytes,.atJob,.atCuts,.old] => some .answer
  | "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index",[.targets,.index] => some .target
  | "core::option::{core::option::Option<T>}::is_some",[.target] => some .isRel
  | "core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq",[.someId,.sym] => some .isSym
  | "core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq",[.someId,.eh] => some .isFrame
  | "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index",[.previous,.index] => some .oldRef
  | _,_ => none

def pack (ty : String) (k : Option Nat) (vs : List V) : Option V :=
  match ty,k,vs with
  | "core::option::Option<bald_input_types::SectionId>",some 1,[.id] => some .someId
  | "bald_input_cache_patch::Table",some 0,[] => some .rela
  | "bald_input_cache_patch::Table",some 1,[] => some .symbols
  | "bald_input_cache_patch::Table",some 2,[] => some .frames
  | "core::option::Option<bald_input_cache_patch::Table>",some 1,[.rela] => some .relas
  | "core::option::Option<bald_input_cache_patch::Table>",some 1,[.symbols] => some .symtab
  | "core::option::Option<bald_input_cache_patch::Table>",some 1,[.frames] => some .unwind
  | "core::option::Option<bald_input_cache_patch::Table>",some 0,[] => some .ordinary
  | "bald_input_cache_patch::SectionHash",none,[.offset,.newHash] => some .secNote
  | "bald_input_cache_patch::WindowHash",none,[.offset,.newWindow] => some .windowNote
  | _,_,_ => none

def eval (e : Env V) : Rhs → Option V
  | .use a => arg e a
  | .other s => capture e s <|> (do e.lookup (← borrowed s))
  | .call name xs => do call name (← xs.mapM (arg e))
  | .construct ty id xs => do pack ty id (← xs.mapM (arg e))
  | .binary .ne a b => do
    guard (arg e b = some .oldHash)
    match ← arg e a with
    | .newHash => some .different
    | .newWindow => some .differentWindow
    | _ => none
  | .binary (.add .panic) a b => do
    guard (arg e a = some .base)
    takeAs (arg e b) .relative .absolute
  | _ => none

def machine : Machine V := ⟨eval,fun _ => true⟩

end LinkPatch.Builder.Callbacks
