import LinkMutationMachine

/-! Initial cached state, fingerprint arguments, guard operands and
the cursors that deliver corresponding sections and windows. -/
namespace LinkPatch.Builder.File
open Mutation Aeneas.Control.Data

inductive V where
  | cached | patch | empty | data | bytes | decoded | gotBlob | blob | policy | predicate | proofs
  | computed | gotFp | fp | arch | wasArch | different | sections | n | hashes | count | changedCount
  | header | oldHeader | changedHeader | strings | oldStrings | changedStrings | incremental | runsOn
  | vector | aggregate | slice | hash | grouped | changedGroup | origin | no | flags
  | sizeStart | maybeWindows | taken | found | windows | parallel | items | indexed | iter | next
  | residual | reject | candidate | newHash | time | old
  | defer | exhausted | endAt | output | drifted | none | branchHash | oldBranch | changed
  | path | name | len | size | fields | stamp | zero | file | done
  deriving DecidableEq

def place (e : Env V) : String → Option V
  | "_1.patch_file_off" => takeAs (e.lookup "_1") .cached .origin
  | "_1.incremental" => takeAs (e.lookup "_1") .cached .incremental
  | "_1.entry_mtime_off" => takeAs (e.lookup "_1") .cached .stamp
  | "(*_2).fields" => takeAs (e.lookup "_2") .candidate .fields
  | "(_10 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_10") .gotBlob .blob
  | "(_10 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_10") .gotBlob .residual
  | "(_17 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_17") .gotFp .fp
  | "(_17 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_17") .gotFp .residual
  | "(_84 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_84") .found .windows
  | "(_84 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_84") .found .residual
  | "_16.shdr_hash" => takeAs (e.lookup "_16") .fp .header
  | "_9.shdr_hash" => takeAs (e.lookup "_9") .blob .oldHeader
  | "_16.strtab_hash" => takeAs (e.lookup "_16") .fp .strings
  | "_9.strtab_hash" => takeAs (e.lookup "_9") .blob .oldStrings
  | "_9.aggregate_hash" => takeAs (e.lookup "_9") .blob .grouped
  | "_16.branch_hash" => takeAs (e.lookup "_16") .fp .branchHash
  | "_9.branch_hash" => takeAs (e.lookup "_9") .blob .oldBranch
  | p => e.lookup p

def arg (e : Env V) : Arg → Option V
  | .copy p _ | .move p _ => place e p
  | .bool false => some .no
  | .int .u32 0 => some .zero
  | _ => none

def reference (e : Env V) : String → Option V
  | "&(*_1.patch) with_metadata(read _1.patch.metadata)" => takeAs (e.lookup "_1") .cached .patch
  | "&(*(*_2).path) with_metadata(read (*_2).path.metadata)" => takeAs (e.lookup "_2") .candidate .path
  | "&_9.window_proofs" => takeAs (e.lookup "_9") .blob .proofs
  | "&_16.arch" => takeAs (e.lookup "_16") .fp .arch
  | "&_9.arch" => takeAs (e.lookup "_9") .blob .wasArch
  | "&_16.secs" => takeAs (e.lookup "_16") .fp .sections
  | "&_9.sechash" => takeAs (e.lookup "_9") .blob .hashes
  | "&two-phase-mut _16.patch_windows" => takeAs (e.lookup "_16") .fp .maybeWindows
  | "unsize_cast<&'1522 (dyn core::ops::function::Fn<(usize,), bool> + '1523), &bald_input_cache_patch::build_patch_file::{impl core::ops::function::Fn<(usize,), bool> for bald_input_cache_patch::build_patch_file::{closure}<'_0, '_1, '_2, '_3, '_4, '_5>}::{vtable}<'1554, '1555, '1556, '1557, '1558, '1559>>(move _24)" =>
    takeAs (e.lookup "_24") .policy .predicate
  | s => do e.lookup (← borrowed s)

def call (name : String) (xs : List V) : Option V :=
  match name,xs with
  | "core::slice::{[T]}::is_empty",[.patch] => some .empty
  | "bald_input_cache_fingerprint::decode_patch_blob",[.patch] => some .decoded
  | "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch",[.decoded] => some .gotBlob
  | "bald_input_patch_bytes::{impl core::ops::deref::Deref<[u8]> for bald_input_patch_bytes::InputBytes}::deref",[.data] => some .bytes
  | "bald_input_fingerprint::fingerprint_for_patch_reusing",[.bytes,.predicate,.proofs] => some .computed
  | "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch",[.computed] => some .gotFp
  | "core::cmp::PartialEq::ne",[.arch,.wasArch] => some .different
  | "alloc::vec::{alloc::vec::Vec<T>}::len",[.sections] => some .n
  | "alloc::vec::{alloc::vec::Vec<T>}::len",[.hashes] => some .count
  | "alloc::vec::{alloc::vec::Vec<T>}::new",[] => some .vector
  | "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref",[.sections] => some .slice
  | "bald_elf64_view::runs_on::any",[.bytes] => some .runsOn
  | "bald_input_fingerprint::aggregate_hash",[.slice,.aggregate] => some .hash
  | "alloc::vec::from_elem_global",[.no,.n] => some .flags
  | "bald_input_cache_fingerprint::{bald_input_cache_fingerprint::PatchBlobView<'_0>}::section_sizes_offset",[.blob] => some .sizeStart
  | "core::option::{core::option::Option<T>}::take",[.maybeWindows] => some .taken
  | "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch",[.taken] => some .found
  | "alloc::vec::{impl core::iter::traits::collect::IntoIterator<T, alloc::vec::into_iter::IntoIter<T, A>> for alloc::vec::Vec<T>}::into_iter",[.windows] => some .parallel
  | "core::slice::{[T]}::iter",[.slice] => some .items
  | "core::iter::traits::iterator::Iterator::enumerate",[.items] => some .indexed
  | "core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, I> for I}::into_iter",[.indexed] => some .iter
  | "core::iter::adapters::enumerate::{impl core::iter::traits::iterator::Iterator<(usize, Clause0_Item)> for core::iter::adapters::enumerate::Enumerate<I>}::next",[.iter] => some .next
  | "core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual",[.residual] => some .reject
  | "alloc::vec::{impl core::iter::traits::collect::IntoIterator<T, alloc::vec::into_iter::IntoIter<T, A>> for alloc::vec::Vec<T>}::into_iter",[.defer] => some .exhausted
  | "alloc::vec::into_iter::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::into_iter::IntoIter<T, A>}::next",[.exhausted] => some .endAt
  | "alloc::str::{impl alloc::borrow::ToOwned<alloc::string::String> for str}::to_owned",[.path] => some .name
  | "core::slice::{[T]}::len",[.bytes] => some .len
  | _,_ => none

def pack (ty : String) (id : Option Nat) (vs : List V) : Option V :=
  match ty,id,vs with
  | "core::option::Option<bald_input_cache_patch::PatchFile>",some 0,[] => some .reject
  | "core::option::Option<bald_input_cache_patch::PatchFile>",some 1,[.file] => some .done
  | "core::option::Option<alloc::boxed::Box<[bald_elf_drift::Member]>>",some 0,[] => some .none
  | "bald_input_cache_patch::PatchFile",none,
      [.vector,.vector,.none,.changed,.no,.name,.data,.size,.output,.drifted,.vector,.fields,
       .stamp,.newHash,.zero,.vector,.vector,.time] => some .file
  | _,none,[.blob] => do
    if ty.startsWith "bald_input_cache_patch::build_patch_file::{closure}<" then return .policy
    guard (ty.startsWith "bald_input_cache_patch::build_patch_file::{closure#1}<")
    return .aggregate
  | _,_,_ => none

def eval (e : Env V) : Rhs → Option V
  | .use a => arg e a
  | .other s => reference e s
  | .cast .u64 a => takeAs (arg e a) .len .size
  | .construct ty id xs => do pack ty id (← xs.mapM (arg e))
  | .call name xs => do call name (← xs.mapM (arg e))
  | .binary .ne a b => do
    match ← arg e a,← arg e b with
    | .n,.count => some .changedCount
    | .header,.oldHeader => some .changedHeader
    | .strings,.oldStrings => some .changedStrings
    | .hash,.grouped => some .changedGroup
    | .branchHash,.oldBranch => some .changed
    | _,_ => none
  | _ => none

def machine : Machine V := ⟨eval,fun _ => true⟩

end LinkPatch.Builder.File
