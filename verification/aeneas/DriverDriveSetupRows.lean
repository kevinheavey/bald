import Control_bald_output_policy
import Control_bald_elf_memory
import Control_bald_args_common
import Control_bald_args_elf
import Control_DriveSetup
import Control_bald_elf_driver

/-! Reached normal MIR rows. Follow actual successors (including fallback
arms), check every ordered assignment and call and count conditional drops.
Region names on drops vary across modes. Assume normal destruction. -/
namespace LinkReference.Equivalence.DriverDriveSetup
open Aeneas.Control Data
open Control_bald_output_policy Control_bald_elf_memory Control_DriveSetup
open Control_bald_args_common Control_bald_args_elf

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

inductive Input where
  | straight
  | flag (place : String) (value : Bool)
  | tag (place variant : String)

structure Row where
  pc : Nat
  input : Input
  writes : List Write
  drops : Nat

private def choose : Input → Option (Test × String)
  | .straight => none
  | .flag p b => some (.value p, toString b)
  | .tag p v => some (.variant p, v)

private def follows (e : Exit) (i : Input) (next : Option Nat) : Bool :=
  match e, choose i with
  | .jump n, none => next == some n
  | .ret, none => next.isNone
  | .switch t arms fallback, some (test, v) =>
    decide (t = test) && next.isSome && (arms.lookup v <|> fallback) == next
  | _, _ => false

private def extra : Op → Option String
  | .assign .. | .call .. => none
  | .drop _ => some "drop"
  | _ => some "unsupported"

def walk (p : Program) (t : Table) (start : Nat) (stop : Option Nat) (rows : List Row) : Bool :=
  rows.head?.map Row.pc == some start &&
    (rows.zip ((rows.drop 1).map (some ·.pc) ++ [stop])).all fun (r,n) =>
      match p[r.pc]?.join with
      | none => false
      | some b => follows b.exit r.input n && decide (t.row? r.pc = some r.writes) &&
          b.ops.filterMap extra == List.replicate r.drops "drop"

def productionRows (p : Program) (t : Table) : Bool :=
  walk p t 0 none [
    ⟨0, .straight, [⟨"_1", .binary (.shl .panic) (.int .u64 (64)) (.int .i32 (20))⟩,
      ⟨"_2", .binary (.shl .panic) (.int .u64 (160)) (.int .i32 (20))⟩,
      ⟨"_3", .binary (.shl .panic) (.int .u64 (320)) (.int .i32 (20))⟩,
      ⟨"_4", .binary (.shl .panic) (.int .u64 (96)) (.int .i32 (20))⟩,
      ⟨"_5", .binary (.shl .panic) (.int .u64 (96)) (.int .i32 (20))⟩,
      ⟨"_6", .binary (.shl .panic) (.int .u64 (192)) (.int .i32 (20))⟩,
      ⟨"_7", .binary (.shl .panic) (.int .u64 (192)) (.int .i32 (20))⟩,
      ⟨"_0", .construct "bald_output_policy::memory::MemoryPolicy" none [(.int .usize (199)), (.int .usize (176)), (.int .usize (100)), (.move "_1" .u64), (.move "_2" .u64), (.int .usize (512)), (.move "_3" .u64), (.int .usize (256)), (.move "_4" .u64), (.int .usize (200)), (.int .usize (96)), (.move "_5" .u64), (.move "_6" .u64), (.move "_7" .u64)]⟩], 0⟩]

def routeRows (p : Program) (t : Table) (over : Bool) (gc : Bool) (narrow : Bool) : Bool :=
  walk p t 0 none [
    ⟨0, .flag "move _4" over, [⟨"_5", .use (.copy "_2" .usize)⟩,
      ⟨"_6", .use (.copy "_1.compact_general_max_inputs" .usize)⟩,
      ⟨"_4", .binary .gt (.move "_5" .usize) (.move "_6" .usize)⟩], 0⟩,
    ⟨2, .flag "move _7" gc, [⟨"_7", .use (.copy "_3" .bool)⟩], 0⟩,
    ⟨6, .flag "move _12" gc, [⟨"_12", .use (.copy "_3" .bool)⟩], 0⟩,
    ⟨7, .flag "move _13" narrow, [⟨"_14", .use (.copy "_2" .usize)⟩,
      ⟨"_15", .use (.copy "_1.compact_archive_max_inputs" .usize)⟩,
      ⟨"_13", .binary .le (.move "_14" .usize) (.move "_15" .usize)⟩], 0⟩,
    ⟨8, .straight, [⟨"_16", .construct "bald_output_policy::memory::CompactPrepopulateRoute" (some 1) []⟩,
      ⟨"_0", .construct "core::option::Option<bald_output_policy::memory::CompactPrepopulateRoute>" (some 1) [(.move "_16" .other)]⟩], 0⟩,
    ⟨14, .straight, [], 0⟩,
    ⟨15, .straight, [], 0⟩,
    ⟨16, .straight, [], 0⟩]

def archiveRows (p : Program) (t : Table) (below : Bool) : Bool :=
  walk p t 0 none [
    ⟨0, .flag "move _3" below, [⟨"_4", .use (.copy "_2" .u64)⟩,
      ⟨"_5", .use (.copy "_1.compact_archive_min_bytes" .u64)⟩,
      ⟨"_3", .binary .lt (.move "_4" .u64) (.move "_5" .u64)⟩], 0⟩,
    ⟨1, .straight, [⟨"_0", .construct "core::option::Option<usize>" (some 0) []⟩], 0⟩,
    ⟨8, .straight, [], 0⟩]

def arenaRows (p : Program) (t : Table) (large : Bool) : Bool :=
  walk p t 0 none [
    ⟨0, .flag "move _5" large, [⟨"_6", .use (.copy "_2" .usize)⟩,
      ⟨"_5", .binary .ge (.move "_6" .usize) (.int .usize (8192))⟩], 0⟩,
    ⟨14, .straight, [], 0⟩,
    ⟨15, .straight, [⟨"_0", .construct "()<usize, usize>" none [(.int .usize (0)), (.int .usize (0))]⟩], 0⟩,
    ⟨16, .straight, [], 1⟩,
    ⟨17, .straight, [], 0⟩]

def adjustRows (p : Program) (t : Table) (many : Bool) : Bool :=
  walk p t 0 none [
    ⟨0, .flag "move _6" many, [⟨"_7", .use (.copy "_2" .usize)⟩,
      ⟨"_6", .binary .gt (.move "_7" .usize) (.int .usize (4))⟩], 0⟩,
    ⟨14, .straight, [], 0⟩,
    ⟨15, .straight, [⟨"_0", .use (.copy "_2" .usize)⟩], 0⟩,
    ⟨16, .straight, [], 1⟩,
    ⟨17, .straight, [], 0⟩]

def giantRows (p : Program) (t : Table) (small : Bool) : Bool :=
  walk p t 0 none [
    ⟨0, .flag "move _4" small, [⟨"_5", .use (.copy "_2" .usize)⟩,
      ⟨"_6", .use (.copy "_1.giant_min_inputs" .usize)⟩,
      ⟨"_4", .binary .lt (.move "_5" .usize) (.move "_6" .usize)⟩], 0⟩,
    ⟨1, .straight, [⟨"_0", .construct "core::option::Option<u64>" (some 0) []⟩], 0⟩,
    ⟨8, .straight, [], 1⟩,
    ⟨14, .straight, [], 0⟩]

def stockRows (p : Program) (t : Table) (nonzero : Bool) : Bool :=
  walk p t 0 none [
    ⟨0, .straight, [⟨"_6", .use (.copy "_1" .usize)⟩,
      ⟨"_7", .use (.copy "_2" .usize)⟩,
      ⟨"_5", .call "bald_output_policy::memory::{bald_output_policy::memory::MemoryPolicy}::smt_arena_stock" [(.read "bald_output_policy::memory::PRODUCTION" .other), (.move "_6" .usize), (.move "_7" .usize), (.constant "const bald_elf_memory::full_smt_helper_host")]⟩], 0⟩,
    ⟨1, .flag "move _8" nonzero, [⟨"_3", .use (.copy "_5.0" .usize)⟩,
      ⟨"_4", .use (.copy "_5.1" .usize)⟩,
      ⟨"_9", .use (.copy "_3" .usize)⟩,
      ⟨"_8", .binary .ne (.move "_9" .usize) (.int .usize (0))⟩], 0⟩,
    ⟨6, .straight, [⟨"_0", .construct "()" none []⟩], 0⟩,
    ⟨7, .straight, [], 0⟩]

def compactRows (p : Program) (t : Table) : Bool :=
  walk p t 0 none [
    ⟨0, .straight, [⟨"_9", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
      ⟨"_8", .call "core::slice::{[T]}::len" [(.move "_9" .other)]⟩], 0⟩,
    ⟨1, .straight, [⟨"_10", .use (.copy "_4" .bool)⟩,
      ⟨"_7", .call "bald_output_policy::memory::{bald_output_policy::memory::MemoryPolicy}::compact_prepopulate" [(.read "bald_output_policy::memory::PRODUCTION" .other), (.move "_8" .usize), (.move "_10" .bool)]⟩], 0⟩,
    ⟨2, .straight, [⟨"_6", .call "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch" [(.move "_7" .other)]⟩], 0⟩,
    ⟨3, .tag "_6" "core::ops::control_flow::ControlFlow::Continue", [], 0⟩,
    ⟨4, .tag "_5" "bald_output_policy::memory::CompactPrepopulateRoute::Archive", [⟨"_13", .use (.copy "(_6 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_5", .use (.copy "_13" .other)⟩], 0⟩,
    ⟨11, .straight, [⟨"_24", .use (.copy "_5" .other)⟩,
      ⟨"_27", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
      ⟨"_26", .call "core::slice::{[T]}::iter" [(.move "_27" .other)]⟩], 0⟩,
    ⟨12, .straight, [⟨"_29", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
      ⟨"_28", .construct "bald_elf_memory::compact_layout_prepopulate_mib::{closure#2}<'138, '139, '140, '141, '142, '143, '144, '145>" none [(.move "_29" .other)]⟩,
      ⟨"_25", .call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::fold" [(.move "_26" .other), (.int .u64 (0)), (.move "_28" .other)]⟩], 0⟩,
    ⟨13, .tag "_24" "bald_output_policy::memory::CompactPrepopulateRoute::Archive", [], 0⟩,
    ⟨15, .straight, [⟨"_30", .use (.bool false)⟩], 0⟩,
    ⟨16, .flag "move _30" false, [], 0⟩,
    ⟨21, .straight, [⟨"_38", .use (.copy "_25" .u64)⟩,
      ⟨"_37", .call "bald_output_policy::memory::{bald_output_policy::memory::MemoryPolicy}::compact_archive_prepopulate_mib" [(.read "bald_output_policy::memory::PRODUCTION" .other), (.move "_38" .u64)]⟩], 0⟩,
    ⟨22, .straight, [⟨"_39", .construct "bald_elf_memory::compact_layout_prepopulate_mib::{closure#5}<'574, '575, '576, '577, '578>" none []⟩,
      ⟨"_0", .call "core::option::{core::option::Option<T>}::map" [(.move "_37" .other), (.move "_39" .other)]⟩], 0⟩,
    ⟨23, .straight, [], 0⟩,
    ⟨24, .straight, [], 0⟩,
    ⟨25, .straight, [], 0⟩,
    ⟨28, .straight, [], 0⟩]

def priceRows (p : Program) (t : Table) (isArchive : Bool) : Bool :=
  walk p t 0 none [
    ⟨0, .tag "(*_6)" "bald_args_common::InputKind::File", [⟨"_3", .use (.move "_2.0" .u64)⟩,
      ⟨"_4", .use (.move "_2.1" .other)⟩,
      ⟨"_6", .other "&(*_4).kind"⟩], 0⟩,
    ⟨1, .straight, [⟨"_7", .other "&((*_6) as variant bald_args_common::InputKind::File)._0"⟩,
      ⟨"_10", .other "&(*_7)"⟩,
      ⟨"_9", .call "alloc::borrow::{impl core::convert::AsRef<T> for alloc::borrow::Cow<'_0, T, Clause0_Owned>}::as_ref" [(.move "_10" .other)]⟩], 0⟩,
    ⟨2, .straight, [⟨"_8", .other "&(*_9) with_metadata(read _9.metadata)"⟩,
      ⟨"_5", .call "std::path::{std::path::Path}::new" [(.move "_8" .other)]⟩], 0⟩,
    ⟨3, .straight, [], 0⟩,
    ⟨7, .straight, [⟨"_25", .other "&(*_5) with_metadata(read _5.metadata)"⟩,
      ⟨"_24", .call "std::path::{std::path::Path}::extension" [(.move "_25" .other)]⟩], 0⟩,
    ⟨8, .straight, [⟨"_26", .construct "bald_elf_memory::compact_layout_prepopulate_mib::{closure#2}::{closure}<'129, '130, '131, '132, '133, '134, '135, '136, '137>" none []⟩,
      ⟨"_23", .call "core::option::{core::option::Option<T>}::is_some_and" [(.move "_24" .other), (.move "_26" .other)]⟩], 0⟩,
    ⟨9, .flag "move _23" isArchive, [], 0⟩,
    ⟨19, .straight, [⟨"_0", .use (.copy "_3" .u64)⟩], 0⟩,
    ⟨25, .straight, [], 0⟩,
    ⟨26, .straight, [], 0⟩]

def extRows (p : Program) (t : Table) : Bool :=
  walk p t 0 none [
    ⟨0, .straight, [⟨"_3", .use (.move "_2.0" .other)⟩,
      ⟨"_4", .other "&_3"⟩,
      ⟨"_6", .use (.read "bald_elf_memory::compact_layout_prepopulate_mib::{closure#2}::{closure}::{promoted_const}<'23, '24, '25, '26, '27, '28, '29, '30, '_8>" .other)⟩,
      ⟨"_5", .other "&(*_6)"⟩,
      ⟨"_0", .call "core::cmp::impls::{impl core::cmp::PartialEq<&'_0 B> for &'_1 A}::eq" [(.move "_4" .other), (.move "_5" .other)]⟩], 0⟩,
    ⟨1, .straight, [], 0⟩]

def deferRows (p : Program) (t : Table) (few : Bool) : Bool :=
  walk p t 0 none [
    ⟨0, .flag "move _2" few, [⟨"_3", .use (.copy "_1" .usize)⟩,
      ⟨"_2", .binary .lt (.move "_3" .usize) (.int .usize (1024))⟩], 0⟩,
    ⟨1, .straight, [], 0⟩,
    ⟨4, .straight, [⟨"_0", .use (.bool false)⟩], 0⟩,
    ⟨14, .straight, [], 0⟩]

def scheduleRows (p : Program) (t : Table) (deferred : Bool) (strip : Bool) : Bool :=
  walk p t 0 none [
    ⟨0, .straight, [⟨"_7", .use (.copy "_5.0" .bool)⟩,
      ⟨"_8", .use (.copy "_5.1" .bool)⟩,
      ⟨"_9", .use (.copy "_5.2" .bool)⟩,
      ⟨"_10", .use (.copy "_6.0" .usize)⟩,
      ⟨"_11", .use (.copy "_6.1" .bool)⟩,
      ⟨"_13", .use (.copy "_4" .usize)⟩,
      ⟨"_14", .use (.copy "_10" .usize)⟩,
      ⟨"_15", .use (.copy "_3.0" .usize)⟩,
      ⟨"_12", .call "bald_output_policy::memory::{bald_output_policy::memory::MemoryPolicy}::smt_prepopulate_workers" [(.read "bald_output_policy::memory::PRODUCTION" .other), (.move "_13" .usize), (.move "_14" .usize), (.move "_15" .usize), (.constant "const bald_elf_memory::full_smt_helper_host")]⟩], 0⟩,
    ⟨1, .flag "move _17" deferred, [⟨"_17", .use (.copy "_11" .bool)⟩], 0⟩,
    ⟨3, .flag "move _19" strip, [⟨"_19", .use (.copy "_8" .bool)⟩], 0⟩,
    ⟨4, .straight, [⟨"_20", .use (.constant "const bald_output_prepopulate::{bald_output_prepopulate::LayoutPrepopulate}::start_stripped<'27, '28>")⟩,
      ⟨"_16", .other "fn_def_to_fn_ptr(move _20)"⟩], 0⟩,
    ⟨6, .straight, [], 0⟩,
    ⟨7, .straight, [⟨"_22", .use (.copy "_16" .other)⟩,
      ⟨"_25", .other "&(*_1)"⟩,
      ⟨"_24", .call "bald_output_io::{bald_output_io::OutputTransaction}::staging" [(.move "_25" .other)]⟩], 0⟩,
    ⟨8, .straight, [⟨"_23", .other "&(*_24)"⟩,
      ⟨"_26", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_27", .use (.copy "_3" .other)⟩,
      ⟨"_28", .use (.copy "_12" .usize)⟩,
      ⟨"_29", .use (.copy "_7" .bool)⟩,
      ⟨"_30", .use (.copy "_9" .bool)⟩,
      ⟨"_0", .indirect (.move "_22" .other) [(.move "_23" .other), (.move "_26" .other), (.move "_27" .other), (.move "_28" .usize), (.move "_29" .bool), (.move "_30" .bool)]⟩], 0⟩,
    ⟨9, .straight, [], 0⟩]

def eqIcfRows (p : Program) (t : Table) : Bool :=
  walk p t 0 none [
    ⟨0, .straight, [⟨"_4", .other "&(*_1)"⟩,
      ⟨"_3", .other "@discriminant((*_4))"⟩,
      ⟨"_6", .other "&(*_2)"⟩,
      ⟨"_5", .other "@discriminant((*_6))"⟩,
      ⟨"_0", .binary .eq (.move "_3" .isize) (.move "_5" .isize)⟩], 0⟩]

def relocRows (p : Program) (t : Table) : Bool :=
  walk p t 0 none [
    ⟨0, .tag "_1" "bald_args_elf::OutputKind::Executable", [], 0⟩,
    ⟨2, .straight, [⟨"_0", .use (.bool false)⟩], 0⟩,
    ⟨3, .straight, [], 0⟩]

def inspectPreRows (p : Program) (t : Table) (stats : Bool) : Bool :=
  walk p t 0 none [
    ⟨0, .flag "move _4" stats, [⟨"_3", .use (.move "_2.0" .other)⟩,
      ⟨"_4", .use (.copy "(*_1._0).stats" .bool)⟩], 0⟩,
    ⟨11, .straight, [⟨"_0", .construct "()" none []⟩], 0⟩,
    ⟨12, .straight, [], 0⟩]

def noIcfRows (p : Program) (t : Table) : Bool :=
  walk p t 0 none [
    ⟨0, .straight, [⟨"_1", .construct "bald_args_common::IcfArg" (some 0) []⟩,
      ⟨"_0", .other "&_1"⟩], 0⟩]

def extensionRows (p : Program) (t : Table) : Bool :=
  walk p t 0 none [
    ⟨0, .straight, [⟨"_1", .other "&bald_elf_memory::compact_layout_prepopulate_mib::{closure#2}::{closure}::{promoted_const}::{promoted_const} with_metadata(const 1usize)"⟩,
      ⟨"_0", .other "&_1"⟩], 0⟩]

def preRows (p : Program) (t : Table) : Bool :=
  walk p t 0 (some 6) [
    ⟨0, .straight, [⟨"_13", .other "&(*(*_2).common).lib_dirs"⟩,
      ⟨"_12", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" [(.move "_13" .other)]⟩], 0⟩,
    ⟨1, .straight, [⟨"_11", .other "&(*_12) with_metadata(read _12.metadata)"⟩,
      ⟨"_10", .call "core::slice::{[T]}::iter" [(.move "_11" .other)]⟩], 0⟩,
    ⟨2, .straight, [⟨"_9", .call "core::iter::traits::iterator::Iterator::cloned" [(.move "_10" .other)]⟩], 0⟩,
    ⟨3, .straight, [⟨"_15", .other "&(*_1)"⟩,
      ⟨"_14", .call "bald_input_load::{bald_input_load::InputContext<'a>}::search_dirs" [(.move "_15" .other)]⟩], 0⟩,
    ⟨4, .straight, [⟨"_8", .call "core::iter::traits::iterator::Iterator::chain" [(.move "_9" .other), (.move "_14" .other)]⟩], 0⟩,
    ⟨5, .straight, [⟨"_7", .call "core::iter::traits::iterator::Iterator::collect" [(.move "_8" .other)]⟩], 0⟩]

def enterRows (p : Program) (t : Table) (relocatable : Bool) (metadata : String) : Bool :=
  walk p t 0 (some (if metadata == "core::result::Result::Ok" then 6 else 68)) [
    ⟨0, .flag "move _13" true, [⟨"_13", .use (.bool true)⟩], 0⟩,
    ⟨1, .flag "move _14" relocatable, [⟨"_14", .use (.copy "_7" .bool)⟩], 0⟩,
    ⟨2, .straight, [⟨"_18", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
      ⟨"_17", .call "core::slice::{[T]}::len" [(.move "_18" .other)]⟩], 0⟩,
    ⟨3, .straight, [⟨"_19", .use (.copy "_9" .usize)⟩,
      ⟨"_16", .call "bald_elf_memory::start_arena_stock" [(.move "_17" .usize), (.move "_19" .usize)]⟩], 0⟩,
    ⟨4, .straight, [⟨"_21", .use (.copy "_6" .other)⟩,
      ⟨"_20", .call "std::fs::symlink_metadata" [(.move "_21" .other)]⟩], 0⟩,
    ⟨5, .tag "_20" metadata, [], 0⟩]

def smallRows (p : Program) (t : Table) (many : Bool) (compactTag : String) (giantTag : String) (gcTag : String) : Bool :=
  walk p t 68 none [
    ⟨68, .straight, [], 1⟩,
    ⟨69, .straight, [], 0⟩,
    ⟨70, .straight, [⟨"_78", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
      ⟨"_77", .call "core::slice::{[T]}::len" [(.move "_78" .other)]⟩], 0⟩,
    ⟨71, .flag "move _76" many, [⟨"_76", .binary .ge (.move "_77" .usize) (.int .usize (200))⟩], 0⟩,
    ⟨77, .straight, [], 0⟩,
    ⟨78, .straight, [⟨"_83", .use (.bool false)⟩,
      ⟨"_88", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
      ⟨"_89", .use (.copy "_2" .other)⟩,
      ⟨"_90", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
      ⟨"_91", .use (.copy "_8" .bool)⟩,
      ⟨"_87", .call "bald_elf_memory::compact_layout_prepopulate_mib" [(.move "_88" .other), (.move "_89" .other), (.move "_90" .other), (.move "_91" .bool)]⟩], 0⟩,
    ⟨79, .tag "_87" compactTag, [], 0⟩,
    ⟨81, .straight, [⟨"_93", .use (.int .u64 (0))⟩,
      ⟨"_94", .use (.int .u64 (0))⟩,
      ⟨"_97", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
      ⟨"_96", .call "core::slice::{[T]}::len" [(.move "_97" .other)]⟩], 0⟩,
    ⟨82, .straight, [⟨"_99", .other "&_2"⟩,
      ⟨"_100", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
      ⟨"_101", .other "&mut _93"⟩,
      ⟨"_102", .other "&mut _94"⟩,
      ⟨"_98", .construct "bald_elf_memory::start_layout_prepopulate::{closure#1}<'396, '397, '398, '399, '400, '401, '402, '403, '404, '405, '406, '407, '408, '409>" none [(.move "_99" .other), (.move "_100" .other), (.move "_101" .other), (.move "_102" .other)]⟩,
      ⟨"_95", .call "bald_output_policy::memory::{bald_output_policy::memory::MemoryPolicy}::layout_prepopulate_input_bytes" [(.read "bald_output_policy::memory::PRODUCTION" .other), (.move "_96" .usize), (.move "_98" .other)]⟩], 0⟩,
    ⟨83, .tag "_95" giantTag, [], 0⟩,
    ⟨88, .straight, [⟨"_117", .use (.copy "_8" .bool)⟩,
      ⟨"_119", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
      ⟨"_120", .other "&_2"⟩,
      ⟨"_118", .construct "bald_elf_memory::start_layout_prepopulate::{closure#2}<'565, '566, '567, '568, '569, '570, '571, '572, '573, '574, '575, '576>" none [(.move "_119" .other), (.move "_120" .other)]⟩,
      ⟨"_116", .call "core::bool::{bool}::then" [(.move "_117" .bool), (.move "_118" .other)]⟩], 0⟩,
    ⟨89, .straight, [⟨"_115", .call "core::option::{core::option::Option<core::option::Option<T>>}::flatten" [(.move "_116" .other)]⟩], 0⟩,
    ⟨90, .tag "_115" gcTag, [], 0⟩,
    ⟨185, .straight, [⟨"_113", .construct "core::option::Option<bald_output_prepopulate::LayoutPrepopulate>" (some 0) []⟩,
      ⟨"_0", .construct "core::result::Result<core::option::Option<bald_output_prepopulate::LayoutPrepopulate>, anyhow::Error>" (some 0) [(.move "_113" .other)]⟩], 1⟩,
    ⟨186, .straight, [], 0⟩,
    ⟨187, .straight, [], 0⟩,
    ⟨190, .straight, [], 0⟩]

def priorRows (p : Program) (t : Table) (several : Bool) (few : Bool) (large : Bool) (short : Bool) (deferable : Bool) (mode : Overflow) : Bool :=
  walk p t 6 (some 32) [
    ⟨6, .straight, [⟨"_22", .use (.move "(_20 as variant core::result::Result::Ok)._0" .other)⟩,
      ⟨"_25", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
      ⟨"_24", .call "core::slice::{[T]}::len" [(.move "_25" .other)]⟩], 0⟩,
    ⟨7, .flag "move _23" several, [⟨"_23", .binary .ge (.move "_24" .usize) (.int .usize (64))⟩], 0⟩,
    ⟨12, .straight, [], 0⟩,
    ⟨13, .straight, [⟨"_32", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
      ⟨"_31", .call "core::slice::{[T]}::len" [(.move "_32" .other)]⟩], 0⟩,
    ⟨14, .flag "move _30" few, [⟨"_30", .binary .lt (.move "_31" .usize) (.int .usize (256))⟩], 0⟩,
    ⟨15, .straight, [⟨"_35", .other "&_22"⟩,
      ⟨"_34", .call "std::fs::{std::fs::Metadata}::len" [(.move "_35" .other)]⟩], 0⟩,
    ⟨16, .flag "move _33" large, [⟨"_36", .binary (.shl mode) (.int .u64 (32)) (.int .i32 (20))⟩,
      ⟨"_33", .binary .ge (.move "_34" .u64) (.move "_36" .u64)⟩], 0⟩,
    ⟨17, .straight, [], 0⟩,
    ⟨18, .straight, [⟨"_41", .other "&_22"⟩,
      ⟨"_40", .call "std::fs::{std::fs::Metadata}::len" [(.move "_41" .other)]⟩], 0⟩,
    ⟨19, .straight, [⟨"_42", .binary (.shl mode) (.int .u64 (8)) (.int .i32 (30))⟩,
      ⟨"_39", .call "core::cmp::impls::{impl core::cmp::Ord for u64}::min" [(.move "_40" .u64), (.move "_42" .u64)]⟩], 0⟩,
    ⟨20, .straight, [⟨"_38", .call "core::convert::num::ptr_try_from_impls::{impl core::convert::TryFrom<u64, core::num::error::TryFromIntError> for usize}::try_from" [(.move "_39" .u64)]⟩], 0⟩,
    ⟨21, .straight, [⟨"_44", .not (.int .usize (4095))⟩,
      ⟨"_43", .binary .and (.read "core::num::{usize}::MAX" .usize) (.move "_44" .usize)⟩,
      ⟨"_37", .call "core::result::{core::result::Result<T, E>}::unwrap_or" [(.move "_38" .other), (.move "_43" .usize)]⟩], 0⟩,
    ⟨22, .flag "move _46" short, [⟨"_47", .use (.copy "_37" .usize)⟩,
      ⟨"_48", .binary (.shl mode) (.int .usize (512)) (.int .i32 (20))⟩,
      ⟨"_46", .binary .lt (.move "_47" .usize) (.move "_48" .usize)⟩], 0⟩,
    ⟨23, .straight, [⟨"_45", .use (.int .usize (4))⟩], 0⟩,
    ⟨25, .straight, [⟨"_52", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
      ⟨"_51", .call "core::slice::{[T]}::len" [(.move "_52" .other)]⟩], 0⟩,
    ⟨26, .flag "move _50" deferable, [⟨"_50", .binary .ge (.move "_51" .usize) (.int .usize (256))⟩], 0⟩,
    ⟨29, .straight, [⟨"_49", .use (.bool false)⟩], 0⟩,
    ⟨30, .straight, [⟨"_57", .other "&(*_5)"⟩,
      ⟨"_58", .other "&(*_6) with_metadata(read _6.metadata)"⟩,
      ⟨"_60", .use (.copy "_37" .usize)⟩,
      ⟨"_61", .use (.copy "_37" .usize)⟩,
      ⟨"_59", .construct "()<usize, usize>" none [(.move "_60" .usize), (.move "_61" .usize)]⟩,
      ⟨"_62", .use (.copy "_45" .usize)⟩,
      ⟨"_64", .use (.copy "_10" .bool)⟩,
      ⟨"_66", .use (.copy "_12" .bool)⟩,
      ⟨"_65", .not (.move "_66" .bool)⟩,
      ⟨"_63", .construct "()<bool, bool, bool>" none [(.bool false), (.move "_64" .bool), (.move "_65" .bool)]⟩,
      ⟨"_68", .use (.copy "_9" .usize)⟩,
      ⟨"_69", .use (.copy "_49" .bool)⟩,
      ⟨"_67", .construct "()<usize, bool>" none [(.move "_68" .usize), (.move "_69" .bool)]⟩,
      ⟨"_56", .call "bald_elf_memory::start_scheduled_preparation" [(.move "_57" .other), (.move "_58" .other), (.move "_59" .other), (.move "_62" .usize), (.move "_63" .other), (.move "_67" .other)]⟩], 0⟩,
    ⟨31, .straight, [⟨"_55", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" [(.move "_56" .other)]⟩], 0⟩]

def residualRows (p : Program) (t : Table) : Bool :=
  walk p t 32 none [
    ⟨32, .tag "_55" "core::ops::control_flow::ControlFlow::Break", [], 0⟩,
    ⟨49, .straight, [⟨"_70", .use (.move "(_55 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_71", .use (.move "_70" .other)⟩,
      ⟨"_0", .call "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual" [(.move "_71" .other)]⟩], 0⟩,
    ⟨50, .straight, [], 1⟩,
    ⟨51, .straight, [], 0⟩,
    ⟨52, .straight, [], 1⟩,
    ⟨53, .straight, [], 1⟩,
    ⟨54, .straight, [], 0⟩,
    ⟨190, .straight, [], 0⟩]

end LinkReference.Equivalence.DriverDriveSetup
