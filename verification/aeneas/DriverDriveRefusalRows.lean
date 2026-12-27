import DriverDriveImplicitRows
import Control_DriveRefusal

/-! Normal MIR segments. Reuse the checked successor, operand and drop
decoder. Stops name the next block, including the loop back edge at 23.
The paths with a candidate script or singleton match are unsupported. -/
namespace LinkReference.Equivalence.DriverDriveRefusal
open Aeneas.Control Data DriverDriveImplicit
open Control_bald_elf_driver Control_DriveRefusal

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def moves (ns : List Nat) : List Arg := ns.map fun n => .move ("_" ++ toString n) .other

def constants : Bool :=
  walk fn_zero data_fn_zero 0 none [
    ⟨0, .straight, [⟨"_1", .use (.int .u8 0)⟩, ⟨"_0", .other "&_1"⟩], []⟩] &&
  walk fn_limit data_fn_limit 0 none [
    ⟨0, .straight, [⟨"_0", .binary (.shl .panic) (.int .u64 16) (.int .i32 20)⟩], []⟩]

def openPath (t : Table) (ok : Bool) : Bool :=
  walk fn_readScript t 0 (some (if ok then 6 else 17)) [
    ⟨0, .straight,
      [⟨"_4", .use (.copy "_1" .other)⟩,
      ⟨"_3", .call "std::fs::metadata" (moves [4])⟩], []⟩,
    ⟨1, .straight,
      [⟨"_5", .construct "bald_elf_driver::script_errors::read::{closure}<'38>" none []⟩,
      ⟨"_2", .call "core::result::{core::result::Result<T, E>}::is_ok_and" (moves [3,5])⟩], []⟩,
    ⟨2, .straight,
      [⟨"_10", .use (.copy "_2" .bool)⟩,
      ⟨"_12", .other "&_1"⟩,
      ⟨"_11", .construct "bald_elf_driver::script_errors::read::{closure#1}<'56, '57, '58>" none (moves [12])⟩,
      ⟨"_9", .call "core::bool::{bool}::then" [(.move "_10" .bool), (.move "_11" .other)]⟩], []⟩,
    ⟨3, .straight,
      [⟨"_8", .call "core::option::{core::option::Option<core::option::Option<T>>}::flatten" (moves [9])⟩], []⟩,
    ⟨4, .straight,
      [⟨"_7", .call "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch" (moves [8])⟩], []⟩,
    ⟨5, .tag "_7" (tryTag ok), [], []⟩]

def noBytes (t : Table) : Bool :=
  walk fn_readScript t 17 none [
    ⟨17, .straight,
      [⟨"_13", .use (.copy "(_7 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_14", .use (.copy "_13" .other)⟩,
      ⟨"_0", .call "core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual" (moves [14])⟩], []⟩,
    ⟨18, .straight, [], ["conditional_drop[core::ops::control_flow::ControlFlow::{impl core::marker::Destruct for core::ops::control_flow::ControlFlow<B, C>}::drop_glue<'117, core::option::Option<!>, alloc::vec::Vec<u8>>] _7 -> bb19 (unwind: bb29)"]⟩,
    ⟨19, .straight, [], []⟩,
    ⟨20, .straight, [], []⟩]

def checkZero (t : Table) : Bool :=
  walk fn_readScript t 6 none [
    ⟨6, .straight,
      [⟨"_15", .use (.move "(_7 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_6", .use (.move "_15" .other)⟩], ["conditional_drop[alloc::vec::Vec::{impl core::marker::Destruct for alloc::vec::Vec<T>}::drop_glue<'109, u8, alloc::alloc::Global>] _15 -> bb7 (unwind: bb21)"]⟩,
    ⟨7, .straight, [], ["conditional_drop[core::ops::control_flow::ControlFlow::{impl core::marker::Destruct for core::ops::control_flow::ControlFlow<B, C>}::drop_glue<'110, core::option::Option<!>, alloc::vec::Vec<u8>>] _7 -> bb8 (unwind: bb15)"]⟩,
    ⟨8, .straight,
      [⟨"_20", .other "&_6"⟩,
      ⟨"_19", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" (moves [20])⟩], []⟩,
    ⟨9, .straight,
      [⟨"_18", .other "&(*_19) with_metadata(read _19.metadata)"⟩,
      ⟨"_24", .use (.read "bald_elf_driver::script_errors::read::{promoted_const}<'118>" .other)⟩,
      ⟨"_22", .other "&(*_24)"⟩,
      ⟨"_21", .other "&(*_22)"⟩,
      ⟨"_17", .call "core::slice::{[T]}::contains" (moves [18,21])⟩], []⟩,
    ⟨10, .straight,
      [⟨"_16", .not (.move "_17" .bool)⟩,
      ⟨"_23", .use (.move "_6" .other)⟩,
      ⟨"_0", .call "core::bool::{bool}::then_some" [(.move "_16" .bool), (.move "_23" .other)]⟩], []⟩,
    ⟨11, .straight, [], ["conditional_drop[alloc::vec::Vec::{impl core::marker::Destruct for alloc::vec::Vec<T>}::drop_glue<'129, u8, alloc::alloc::Global>] _6 -> bb12 (unwind: bb29)"]⟩,
    ⟨12, .straight, [], []⟩,
    ⟨20, .straight, [], []⟩]

def readClosure (t : Table) : Bool :=
  walk fn_readBytes t 0 none [
    ⟨0, .straight,
      [⟨"_4", .use (.copy "(*_1._0)" .other)⟩,
      ⟨"_3", .call "std::fs::read" (moves [4])⟩], []⟩,
    ⟨1, .straight,
      [⟨"_0", .call "core::result::{core::result::Result<T, E>}::ok" (moves [3])⟩], []⟩,
    ⟨2, .straight, [], []⟩]

def metadataPath (t : Table) : Bool :=
  walk fn_smallFile t 0 none [
    ⟨0, .straight,
      [⟨"_3", .use (.move "_2.0" .other)⟩,
      ⟨"_5", .other "&_3"⟩,
      ⟨"_4", .call "std::fs::{std::fs::Metadata}::is_file" (moves [5])⟩], []⟩,
    ⟨1, .flag "move _4" true, [], []⟩,
    ⟨2, .straight,
      [⟨"_7", .other "&_3"⟩,
      ⟨"_6", .call "std::fs::{std::fs::Metadata}::len" (moves [7])⟩], []⟩,
    ⟨3, .straight,
      [⟨"_0", .binary .le (.move "_6" .u64) (.read "bald_elf_driver::script_errors::LARGEST" .u64)⟩], []⟩,
    ⟨5, .straight, [], []⟩]

def beforePath (t : Table) (ok : Bool) : Bool :=
  walk fn_quoted t 0 (some (if ok then 4 else 11)) [
    ⟨0, .straight,
      [⟨"_3", .use (.move "_2.0" .other)⟩,
      ⟨"_15", .other "&(*(*_1)._0)"⟩,
      ⟨"_14", .call "alloc::string::{impl core::ops::deref::Deref<str> for alloc::string::String}::deref" (moves [15])⟩], []⟩,
    ⟨1, .straight,
      [⟨"_13", .other "&(*_14) with_metadata(read _14.metadata)"⟩,
      ⟨"_16", .use (.copy "_3" .other)⟩,
      ⟨"_12", .call "core::str::{str}::split_once" (moves [13,16])⟩], []⟩,
    ⟨2, .straight,
      [⟨"_11", .call "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch" (moves [12])⟩], []⟩,
    ⟨3, .tag "_11" (tryTag ok), [], []⟩]

def tickPath (t : Table) (ok : Bool) : Bool :=
  walk fn_quoted t 4 (some (if ok then 7 else 9)) [
    ⟨4, .straight,
      [⟨"_19", .use (.copy "(_11 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_10", .use (.copy "_19" .other)⟩,
      ⟨"_9", .other "&(*_10.1) with_metadata(read _10.1.metadata)"⟩,
      ⟨"_8", .call "core::str::{str}::split_once" [(.move "_9" .other), (.constant "const '`'")]⟩], []⟩,
    ⟨5, .straight,
      [⟨"_7", .call "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch" (moves [8])⟩], []⟩,
    ⟨6, .tag "_7" (tryTag ok), [], []⟩]

def noBefore (t : Table) : Bool :=
  walk fn_quoted t 11 none [
    ⟨11, .straight,
      [⟨"_17", .use (.copy "(_11 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_18", .use (.copy "_17" .other)⟩,
      ⟨"_0", .call "core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual" (moves [18])⟩], []⟩,
    ⟨12, .straight, [], []⟩,
    ⟨13, .straight, [], []⟩,
    ⟨14, .straight, [], []⟩]

def noTick (t : Table) : Bool :=
  walk fn_quoted t 9 none [
    ⟨9, .straight,
      [⟨"_20", .use (.copy "(_7 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_21", .use (.copy "_20" .other)⟩,
      ⟨"_0", .call "core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual" (moves [21])⟩], []⟩,
    ⟨10, .straight, [], []⟩,
    ⟨13, .straight, [], []⟩,
    ⟨14, .straight, [], []⟩]

def gotTick (t : Table) : Bool :=
  walk fn_quoted t 7 none [
    ⟨7, .straight,
      [⟨"_22", .use (.copy "(_7 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_6", .use (.copy "_22" .other)⟩,
      ⟨"_5", .other "&(*_6.0) with_metadata(read _6.0.metadata)"⟩,
      ⟨"_4", .call "core::str::{str}::as_bytes" (moves [5])⟩], []⟩,
    ⟨8, .straight,
      [⟨"_0", .construct "core::option::Option<&'172 [u8]>" (some 1) (moves [4])⟩], []⟩,
    ⟨14, .straight, [], []⟩]

def suffixPath (t : Table) : Bool :=
  walk fn_suffix t 0 none [
    ⟨0, .straight,
      [⟨"_3", .use (.move "_2.0" .other)⟩,
      ⟨"_6", .other "&(*_1._0)"⟩,
      ⟨"_5", .call "alloc::string::{impl core::ops::deref::Deref<str> for alloc::string::String}::deref" (moves [6])⟩], []⟩,
    ⟨1, .straight,
      [⟨"_4", .other "&(*_5) with_metadata(read _5.metadata)"⟩,
      ⟨"_7", .other "&bald_elf_driver::script_errors::locate::{impl core::ops::function::FnOnce<(&'_7 &'_5 [u8],), bool> for bald_elf_driver::script_errors::locate::{closure#1}<'_0, '_1, '_2, '_3, '_4, '_5, '_6>}::call_once::{promoted_const} with_metadata(const 24usize)"⟩,
      ⟨"_0", .call "core::str::{str}::ends_with" (moves [4,7])⟩], []⟩,
    ⟨2, .straight, [], []⟩]

def filePath (t : Table) : Bool :=
  walk fn_inputPath t 0 none [
    ⟨0, .straight,
      [⟨"_3", .use (.move "_2.0" .other)⟩,
      ⟨"_5", .other "&(*_3).kind"⟩,
      ⟨"_4", .call "bald_args_common::{bald_args_common::InputKind<'_0>}::file_path" (moves [5])⟩], []⟩,
    ⟨1, .straight,
      [⟨"_0", .call "core::option::{core::option::Option<T>}::map" [(.move "_4" .other), (.constant "const std::path::{impl core::convert::From<&'_0 T> for std::path::PathBuf}::from<'1, str>[std::ffi::os_str::{impl core::convert::AsRef<std::ffi::os_str::OsStr> for str}]")]⟩], []⟩,
    ⟨2, .straight, [], []⟩]

def filtered (t : Table) (hit : Bool) : Bool :=
  walk fn_locate t 0 (some (if hit then 7 else 98)) [
    ⟨0, .straight,
      [⟨"_8", .other "&_1"⟩,
      ⟨"_7", .construct "()<&'313 anyhow::Error>" none (moves [8])⟩,
      ⟨"_11", .other "&(*_7.0)"⟩,
      ⟨"_10", .call "core::fmt::rt::{core::fmt::rt::Argument<'_0>}::new_display" (moves [11])⟩], []⟩,
    ⟨1, .straight,
      [⟨"_9", .array (moves [10])⟩,
      ⟨"_117", .array [(.int .u8 (193)), (.int .u8 (32)), (.int .u8 (0)), (.int .u8 (128)), (.int .u8 (96)), (.int .u8 (0))]⟩,
      ⟨"_13", .other "&_117"⟩,
      ⟨"_12", .other "&(*_13)"⟩,
      ⟨"_15", .other "&_9"⟩,
      ⟨"_14", .other "&(*_15)"⟩,
      ⟨"_6", .call "core::fmt::{core::fmt::Arguments<'a>}::new" (moves [12,14])⟩], []⟩,
    ⟨2, .straight,
      [⟨"_5", .call "alloc::fmt::format" (moves [6])⟩], []⟩,
    ⟨3, .straight,
      [⟨"_4", .call "core::hint::must_use" (moves [5])⟩], []⟩,
    ⟨4, .straight,
      [⟨"_17", .other "&_4"⟩,
      ⟨"_16", .construct "bald_elf_driver::script_errors::locate::{closure}<'335, '336, '337, '338, '339, '340, '341>" none (moves [17])⟩,
      ⟨"_21", .other "&_16"⟩,
      ⟨"_24", .other "&bald_elf_driver::script_errors::locate::{promoted_const} with_metadata(const 18usize)"⟩,
      ⟨"_23", .other "&(*_24) with_metadata(read _24.metadata)"⟩,
      ⟨"_22", .construct "()<&'343 str>" none (moves [23])⟩,
      ⟨"_20", .call "bald_elf_driver::script_errors::locate::{impl core::ops::function::Fn<(&'_7 str,), core::option::Option<&'_5 [u8]>> for bald_elf_driver::script_errors::locate::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6>}::call" (moves [21,22])⟩], []⟩,
    ⟨5, .straight,
      [⟨"_26", .other "&_4"⟩,
      ⟨"_25", .construct "bald_elf_driver::script_errors::locate::{closure#1}<'373, '374, '375, '376, '377, '378, '379>" none (moves [26])⟩,
      ⟨"_19", .call "core::option::{core::option::Option<T>}::filter" (moves [20,25])⟩], []⟩,
    ⟨6, .tag "_19" (optTag hit), [], []⟩]

def early (t : Table) : Bool :=
  walk fn_locate t 98 none [
    ⟨98, .straight,
      [⟨"_0", .use (.move "_1" .other)⟩], []⟩,
    ⟨99, .straight, [], ["conditional_drop[alloc::string::String::{impl core::marker::Destruct for alloc::string::String}::drop_glue<'538>] _4 -> bb100 (unwind: bb106)"]⟩,
    ⟨100, .straight, [], ["conditional_drop[anyhow::Error::{impl core::marker::Destruct for anyhow::Error}::drop_glue<'547>] _1 -> bb101 (unwind: bb107)"]⟩,
    ⟨101, .straight, [], []⟩]

def collectPaths (t : Table) : Bool :=
  walk fn_locate t 7 (some (23)) [
    ⟨7, .straight,
      [⟨"_18", .use (.copy "(_19 as variant core::option::Option::Some)._0" .other)⟩,
      ⟨"_29", .other "&_16"⟩,
      ⟨"_32", .other "&bald_elf_driver::script_errors::locate::{promoted_const#1} with_metadata(const 19usize)"⟩,
      ⟨"_31", .other "&(*_32) with_metadata(read _32.metadata)"⟩,
      ⟨"_30", .construct "()<&'518 str>" none (moves [31])⟩,
      ⟨"_28", .call "bald_elf_driver::script_errors::locate::{impl core::ops::function::Fn<(&'_7 str,), core::option::Option<&'_5 [u8]>> for bald_elf_driver::script_errors::locate::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6>}::call" (moves [29,30])⟩], []⟩,
    ⟨8, .straight,
      [⟨"_33", .other "&(*_18) with_metadata(read _18.metadata)"⟩,
      ⟨"_27", .call "core::option::{core::option::Option<T>}::unwrap_or" (moves [28,33])⟩], []⟩,
    ⟨9, .straight,
      [⟨"_38", .other "&(*(*_3).common).inputs"⟩,
      ⟨"_37", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" (moves [38])⟩], []⟩,
    ⟨10, .straight,
      [⟨"_36", .other "&(*_37) with_metadata(read _37.metadata)"⟩,
      ⟨"_35", .call "core::slice::{[T]}::iter" (moves [36])⟩], []⟩,
    ⟨11, .straight,
      [⟨"_39", .construct "bald_elf_driver::script_errors::locate::{closure#2}<'572, '573, '574, '575, '576, '577, '578>" none []⟩,
      ⟨"_34", .call "core::iter::traits::iterator::Iterator::filter_map" (moves [35,39])⟩], []⟩,
    ⟨12, .straight,
      [⟨"_46", .other "&(*(*_3).common).aux_files"⟩,
      ⟨"_45", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" (moves [46])⟩], []⟩,
    ⟨13, .straight,
      [⟨"_44", .other "&(*_45) with_metadata(read _45.metadata)"⟩,
      ⟨"_43", .call "core::slice::{[T]}::iter" (moves [44])⟩], []⟩,
    ⟨14, .straight,
      [⟨"_42", .call "core::iter::traits::iterator::Iterator::cloned" (moves [43])⟩], []⟩,
    ⟨15, .straight,
      [⟨"_47", .use (.move "_34" .other)⟩,
      ⟨"_41", .call "core::iter::traits::iterator::Iterator::chain" (moves [42,47])⟩], []⟩,
    ⟨16, .straight,
      [⟨"_40", .call "core::iter::traits::iterator::Iterator::collect" (moves [41])⟩], []⟩,
    ⟨17, .straight,
      [⟨"_51", .other "&mut _40"⟩,
      ⟨"_50", .call "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut" (moves [51])⟩], []⟩,
    ⟨18, .straight,
      [⟨"_49", .other "&two-phase-mut (*_50) with_metadata(read _50.metadata)"⟩,
      ⟨"_48", .call "alloc::slice::{[T]}::sort" (moves [49])⟩], []⟩,
    ⟨19, .straight,
      [⟨"_53", .other "&two-phase-mut _40"⟩,
      ⟨"_52", .call "alloc::vec::{alloc::vec::Vec<T>}::dedup" (moves [53])⟩], []⟩,
    ⟨20, .straight,
      [⟨"_54", .call "alloc::vec::{alloc::vec::Vec<T>}::new" []⟩], []⟩,
    ⟨21, .straight,
      [⟨"_56", .use (.move "_40" .other)⟩,
      ⟨"_55", .call "alloc::vec::{impl core::iter::traits::collect::IntoIterator<T, alloc::vec::into_iter::IntoIter<T, A>> for alloc::vec::Vec<T>}::into_iter" (moves [56])⟩], []⟩,
    ⟨22, .straight,
      [⟨"_57", .use (.move "_55" .other)⟩], []⟩]

def nextPath (t : Table) (more : Bool) : Bool :=
  walk fn_locate t 23 (some (if more then 51 else 25)) [
    ⟨23, .straight,
      [⟨"_60", .other "&mut _57"⟩,
      ⟨"_59", .other "&two-phase-mut (*_60)"⟩,
      ⟨"_58", .call "alloc::vec::into_iter::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::into_iter::IntoIter<T, A>}::next" (moves [59])⟩], []⟩,
    ⟨24, .tag "_58" (optTag more), [], []⟩]

def skipPath (t : Table) (script : Bool) : Bool :=
  walk fn_locate t 51 (some (23)) [
    ⟨51, .straight,
      [⟨"_61", .use (.move "(_58 as variant core::option::Option::Some)._0" .other)⟩,
      ⟨"_69", .other "&(*_2)"⟩,
      ⟨"_73", .other "&_61"⟩,
      ⟨"_72", .other "&(*_73)"⟩,
      ⟨"_71", .call "std::path::{impl core::ops::deref::Deref<std::path::Path> for std::path::PathBuf}::deref" (moves [72])⟩], []⟩,
    ⟨52, .straight,
      [⟨"_70", .other "&(*_71) with_metadata(read _71.metadata)"⟩,
      ⟨"_68", .call "bald_input_load::{bald_input_load::InputContext<'a>}::resolve" (moves [69,70])⟩], []⟩,
    ⟨53, .straight,
      [⟨"_67", .other "&_68"⟩,
      ⟨"_66", .other "&(*_67)"⟩,
      ⟨"_65", .call "alloc::borrow::{impl core::ops::deref::Deref<B> for alloc::borrow::Cow<'_0, B, Clause0_Owned>}::deref" (moves [66])⟩], []⟩,
    ⟨54, .straight,
      [⟨"_64", .other "&(*_65) with_metadata(read _65.metadata)"⟩,
      ⟨"_63", .call "bald_elf_driver::script_errors::read" (moves [64])⟩], []⟩,
    ⟨55, .tag "_63" (optTag script), [], []⟩,
    ⟨77, .straight, [], ["conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'1476, alloc::vec::Vec<u8>>] _63 -> bb78 (unwind: bb82)"]⟩,
    ⟨78, .straight, [], ["conditional_drop[alloc::borrow::Cow::{impl core::marker::Destruct for alloc::borrow::Cow<'a, B, Clause0_Owned>}::drop_glue<'1481, '1482, std::path::Path, std::path::PathBuf>[std::path::{impl alloc::borrow::ToOwned<std::path::PathBuf> for std::path::Path}]] _68 -> bb79 (unwind: bb84)"]⟩,
    ⟨79, .straight, [], ["conditional_drop[std::path::PathBuf::{impl core::marker::Destruct for std::path::PathBuf}::drop_glue<'1495>] _61 -> bb80 (unwind: bb85)"]⟩,
    ⟨80, .straight, [], ["conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'1506, std::path::PathBuf>] _58 -> bb81 (unwind: bb88)"]⟩,
    ⟨81, .straight, [], []⟩]

def lastPath (t : Table) (singleton : Bool) : Bool :=
  walk fn_locate t 25 none [
    ⟨25, .straight, [], ["conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'1437, std::path::PathBuf>] _58 -> bb26 (unwind: bb88)"]⟩,
    ⟨26, .straight, [], ["conditional_drop[alloc::vec::into_iter::IntoIter::{impl core::marker::Destruct for alloc::vec::into_iter::IntoIter<T, A>}::drop_glue<'1450, std::path::PathBuf, alloc::alloc::Global>] _57 -> bb27 (unwind: bb89)"]⟩,
    ⟨27, .straight, [], ["conditional_drop[alloc::vec::into_iter::IntoIter::{impl core::marker::Destruct for alloc::vec::into_iter::IntoIter<T, A>}::drop_glue<'1460, std::path::PathBuf, alloc::alloc::Global>] _55 -> bb28 (unwind: bb93)"]⟩,
    ⟨28, .straight,
      [⟨"_91", .other "&_54"⟩,
      ⟨"_92", .construct "core::ops::range::RangeFull" none []⟩,
      ⟨"_90", .call "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index" (moves [91,92])⟩], []⟩,
    ⟨29, .flag "move _96" singleton,
      [⟨"_89", .other "&(*_90) with_metadata(read _90.metadata)"⟩,
      ⟨"_94", .use (.copy "_89.metadata" .usize)⟩,
      ⟨"_93", .use (.move "_94" .usize)⟩,
      ⟨"_95", .use (.int .usize (1))⟩,
      ⟨"_96", .binary .eq (.move "_93" .usize) (.move "_95" .usize)⟩], []⟩,
    ⟨48, .straight,
      [⟨"_0", .use (.move "_1" .other)⟩], ["conditional_drop[alloc::vec::Vec::{impl core::marker::Destruct for alloc::vec::Vec<T>}::drop_glue<'1477, (std::path::PathBuf, usize), alloc::alloc::Global>] _54 -> bb49 (unwind: bb96)"]⟩,
    ⟨49, .straight, [], ["conditional_drop[alloc::vec::Vec::{impl core::marker::Destruct for alloc::vec::Vec<T>}::drop_glue<'1486, std::path::PathBuf, alloc::alloc::Global>] _40 -> bb50 (unwind: bb102)"]⟩,
    ⟨50, .straight, [], []⟩,
    ⟨99, .straight, [], ["conditional_drop[alloc::string::String::{impl core::marker::Destruct for alloc::string::String}::drop_glue<'538>] _4 -> bb100 (unwind: bb106)"]⟩,
    ⟨100, .straight, [], ["conditional_drop[anyhow::Error::{impl core::marker::Destruct for anyhow::Error}::drop_glue<'547>] _1 -> bb101 (unwind: bb107)"]⟩,
    ⟨101, .straight, [], []⟩]

end LinkReference.Equivalence.DriverDriveRefusal
