import Control_bald_args_script
import Control_bald_fast_relink_probe
import Control_bald_elf_driver

/-! Normal MIR path decoder for the empty-script case. Follow the actual
successor for each supplied value, including default variant arms. Check
all ordered writes (including empty rows) against Control.Data and permit
only the indicated drops and place mentions besides assignments and calls.
None as a destination means an actual return. -/
namespace LinkReference.Equivalence.DriverDriveImplicit
open Aeneas.Control Data
open Control_bald_args_script Control_bald_fast_relink_probe Control_bald_elf_driver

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
  extras : List String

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
  | .drop s => some s
  | .mention s => some ("mention " ++ s)
  | _ => some "unsupported"

/-- A second check on the reached table itself. Every destination must be
a bare MIR local. Explicitly exclude the four state-changing callees,
including the in-place binding case that also returns Ok(None). -/
def framed (w : Write) : Bool :=
  (match w.place.toList with
   | '_' :: d :: ds => (d :: ds).all Char.isDigit
   | _ => false) &&
    match w.value with
    | .call f _ => !["bald_args_script::bind_implicit_inputs",
        "bald_output_io::{bald_output_io::OutputTransaction}::discard",
        "bald_input_storage::{bald_input_storage::LinkStorage}::invalidate_name_classes",
        "bald_input_cache_state::veto_rename"].contains f
    | _ => true

def walk (p : Program) (t : Table) (start : Nat) (stop : Option Nat) (rows : List Row) : Bool :=
  rows.head?.map Row.pc == some start &&
    (rows.zip ((rows.drop 1).map (some ·.pc) ++ [stop])).all fun (r,n) =>
      match p[r.pc]?.join with
      | none => false
      | some b => follows b.exit r.input n && decide (t.row? r.pc = some r.writes) &&
          (t.row? r.pc).any (·.all framed) && b.ops.filterMap extra == r.extras

private def moves (ns : List Nat) : List Arg := ns.map fun n => .move ("_" ++ toString n) .other

def replayNone := "bald_args_implicit_directives::Replay::None"
def optTag (present : Bool) := if present then "core::option::Option::Some" else "core::option::Option::None"
def tryTag (ok : Bool) := if ok then "core::ops::control_flow::ControlFlow::Continue"
  else "core::ops::control_flow::ControlFlow::Break"

def replayPath (t : Table) (empty ordered : Bool) : Bool :=
  walk fn_replay t 0 none [
    ⟨0, .straight,
      [⟨"_5", .other "&two-phase-mut (*_3)"⟩,
      ⟨"_4", .call "alloc::vec::{alloc::vec::Vec<T>}::retain" [(.move "_5" .other), (.constant "const bald_input_script::{bald_input_script::ImplicitScript}::has_directives<'48>")]⟩], []⟩,
    ⟨1, .straight,
      [⟨"_7", .other "&(*_3)"⟩,
      ⟨"_6", .call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" (moves [7])⟩], []⟩,
    ⟨2, .flag "move _6" empty, [], []⟩,
    ⟨3, .straight,
      [⟨"_10", .other "&(*_2).script.cli_script_order"⟩,
      ⟨"_9", .call "core::option::{core::option::Option<T>}::as_ref" (moves [10])⟩], []⟩,
    ⟨4, .straight,
      [⟨"_12", .other "&(*_2)"⟩,
      ⟨"_11", .construct "bald_args_script::implicit_replay::{closure}<'57, '58, '59, '60, '61, '62>" none (moves [12])⟩,
      ⟨"_8", .call "core::option::{core::option::Option<T>}::is_some_and" (moves [9,11])⟩], []⟩,
    ⟨5, .flag "move _8" ordered, [], []⟩,
    ⟨7, .straight,
      [⟨"_13", .construct "bald_args_implicit_directives::Replay" (some 0) []⟩,
      ⟨"_0", .construct "core::result::Result<bald_args_implicit_directives::Replay, anyhow::Error>" (some 0) (moves [13])⟩], []⟩,
    ⟨12, .straight, [], []⟩]

def mutatePath (t : Table) (ok : Bool) (kind : String) (bindings : Bool) : Bool :=
  walk fn_mutate t 0 none [
    ⟨0, .straight,
      [⟨"_7", .other "&(*_1)"⟩,
      ⟨"_8", .other "&(*_2)"⟩,
      ⟨"_9", .other "&two-phase-mut (*_3)"⟩,
      ⟨"_6", .call "bald_args_script::implicit_replay" (moves [7,8,9])⟩], []⟩,
    ⟨1, .straight,
      [⟨"_5", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" (moves [6])⟩], []⟩,
    ⟨2, .tag "_5" (tryTag ok), [], []⟩,
    ⟨3, .straight,
      [⟨"_12", .use (.move "(_5 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_4", .use (.move "_12" .other)⟩],
      ["conditional_drop[core::ops::control_flow::ControlFlow::{impl core::marker::Destruct for core::ops::control_flow::ControlFlow<B, C>}::drop_glue<'75, core::result::Result<!, anyhow::Error>, bald_args_implicit_directives::Replay>] _5 -> bb4 (unwind: bb27)"]⟩,
    ⟨4, .tag "_4" kind, [], []⟩,
    ⟨6, .straight,
      [⟨"_13", .use (.bool false)⟩], []⟩,
    ⟨7, .flag "move _13" bindings, [], []⟩,
    ⟨11, .straight,
      [⟨"_18", .other "&(*_1)"⟩,
      ⟨"_19", .other "&(*_2)"⟩,
      ⟨"_20", .other "&two-phase-mut (*_3)"⟩,
      ⟨"_21", .use (.move "_4" .other)⟩,
      ⟨"_0", .call "bald_args_script::implicit_script_args_for" (moves [18,19,20,21])⟩], []⟩,
    ⟨12, .straight, [], []⟩,
    ⟨18, .straight, [], []⟩]

def forPath (t : Table) (kind : String) : Bool :=
  walk fn_applyFor t 0 none [
    ⟨0, .tag "_4" kind, [], []⟩,
    ⟨1, .straight,
      [⟨"_6", .other "&two-phase-mut (*_3)"⟩,
      ⟨"_5", .call "alloc::vec::{alloc::vec::Vec<T>}::clear" (moves [6])⟩], []⟩,
    ⟨2, .straight,
      [⟨"_7", .construct "core::option::Option<(alloc::borrow::Cow<'133, bald_args_common::CommonArgs<'134>, bald_args_common::CommonArgs<'135>>, bald_args_elf::ElfArgs)>" (some 0) []⟩,
      ⟨"_0", .construct "core::result::Result<core::option::Option<(alloc::borrow::Cow<'139, bald_args_common::CommonArgs<'140>, bald_args_common::CommonArgs<'141>>, bald_args_elf::ElfArgs)>, anyhow::Error>" (some 0) (moves [7])⟩],
      ["conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'178, (alloc::borrow::Cow<'172, bald_args_common::CommonArgs<'173>, bald_args_common::CommonArgs<'173>>, bald_args_elf::ElfArgs)>] _7 -> bb3 (unwind: bb75)"]⟩,
    ⟨3, .straight, [], []⟩,
    ⟨54, .straight, [], []⟩]

def noCache (t : Table) (present : Bool) : Bool :=
  walk fn_mark t 0 none [
    ⟨0, .tag "_1" (optTag present), [], []⟩,
    ⟨19, .straight,
      [⟨"_0", .construct "()" none []⟩], []⟩,
    ⟨20, .straight, [], []⟩]

def removeSide (t : Table) (present layout : Bool) : Bool :=
  walk fn_mark t 0 none [
    ⟨0, .tag "_1" (optTag present), [], []⟩,
    ⟨1, .straight,
      [⟨"_3", .use (.copy "(_1 as variant core::option::Option::Some)._0" .other)⟩,
      ⟨"_5", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
      ⟨"_7", .use (.read "bald_fast_relink_probe::SCRIPTED" .other)⟩,
      ⟨"_6", .other "&(*_7) with_metadata(read _7.metadata)"⟩,
      ⟨"_4", .call "bald_input_cache_io::side_file" (moves [5,6])⟩], []⟩,
    ⟨2, .flag "move _8" layout,
      [⟨"_8", .use (.copy "_2" .bool)⟩], []⟩,
    ⟨9, .straight,
      [⟨"_16", .use (.move "_4" .other)⟩,
      ⟨"_15", .call "std::fs::remove_file" (moves [16])⟩], []⟩,
    ⟨10, .straight, [],
      ["conditional_drop[core::result::Result::{impl core::marker::Destruct for core::result::Result<T, E>}::drop_glue<'32, (), core::io::error::Error>] _15 -> bb11 (unwind: bb15)"]⟩,
    ⟨11, .straight,
      [⟨"_0", .construct "()" none []⟩], []⟩,
    ⟨12, .straight, [],
      ["conditional_drop[std::path::PathBuf::{impl core::marker::Destruct for std::path::PathBuf}::drop_glue<'38>] _4 -> bb13 (unwind: bb18)"]⟩,
    ⟨13, .straight, [], []⟩,
    ⟨20, .straight, [], []⟩]

def vetoPath (t : Table) (present : Bool) : Bool :=
  walk fn_veto t 0 none [
    ⟨0, .straight,
      [⟨"_4", .other "&_2"⟩,
      ⟨"_3", .call "core::option::{core::option::Option<T>}::is_some" (moves [4])⟩], []⟩,
    ⟨1, .flag "move _3" present, [], []⟩,
    ⟨7, .straight, [], []⟩,
    ⟨8, .straight,
      [⟨"_0", .construct "()" none []⟩], []⟩,
    ⟨9, .straight, [], []⟩]

def scriptsPath (t : Table) (version ok scripted : Bool) : Bool :=
  walk fn_scripts t 0 none [
    ⟨0, .straight,
      [⟨"_5", .use (.copy "(*_1).input_context" .other)⟩,
      ⟨"_6", .use (.copy "(*_1).output_transaction" .other)⟩,
      ⟨"_12", .other "&(*_3).scripts"⟩,
      ⟨"_11", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" (moves [12])⟩], ["mention _ = (*_1)"]⟩,
    ⟨1, .straight,
      [⟨"_10", .other "&(*_11) with_metadata(read _11.metadata)"⟩,
      ⟨"_9", .call "core::slice::{[T]}::iter" (moves [10])⟩], []⟩,
    ⟨2, .straight,
      [⟨"_8", .other "&two-phase-mut _9"⟩,
      ⟨"_13", .construct "bald_elf_driver::apply_expanded_scripts::{closure}<'276, '277, '278, '279, '280, '281, '282, '283, '284, '285>" none []⟩,
      ⟨"_7", .call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any" (moves [8,13])⟩], []⟩,
    ⟨3, .flag "move _7" version, [], []⟩,
    ⟨7, .straight, [], []⟩,
    ⟨8, .straight,
      [⟨"_23", .other "&(*_3).scripts"⟩,
      ⟨"_22", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" (moves [23])⟩], []⟩,
    ⟨9, .straight,
      [⟨"_21", .other "&(*_22) with_metadata(read _22.metadata)"⟩,
      ⟨"_20", .call "core::slice::{[T]}::iter" (moves [21])⟩], []⟩,
    ⟨10, .straight,
      [⟨"_19", .other "&two-phase-mut _20"⟩,
      ⟨"_18", .call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any" [(.move "_19" .other), (.constant "const bald_input_script::{bald_input_script::ImplicitScript}::has_other_directives<'450>")]⟩], []⟩,
    ⟨11, .straight,
      [⟨"_27", .other "&(*_5)"⟩,
      ⟨"_26", .call "bald_input_load::{bald_input_load::InputContext<'a>}::cache_read" (moves [27])⟩], []⟩,
    ⟨12, .straight,
      [⟨"_25", .call "bald_input_cache_state::{bald_input_cache_state::CacheRead<'link>}::cache_path" (moves [26])⟩], []⟩,
    ⟨13, .straight,
      [⟨"_28", .use (.copy "_18" .bool)⟩,
      ⟨"_24", .call "bald_fast_relink_probe::mark_scripted" [(.move "_25" .other), (.move "_28" .bool)]⟩], []⟩,
    ⟨14, .straight,
      [⟨"_32", .other "&(*(*_2).common)"⟩,
      ⟨"_33", .other "&two-phase-mut (*(*_2).elf)"⟩,
      ⟨"_35", .other "&mut (*_3).scripts"⟩,
      ⟨"_34", .other "&two-phase-mut (*_35)"⟩,
      ⟨"_31", .call "bald_args_script::implicit_script_args_mut" (moves [32,33,34])⟩], []⟩,
    ⟨15, .straight,
      [⟨"_30", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" (moves [31])⟩], []⟩,
    ⟨16, .tag "_30" (tryTag ok), [], []⟩,
    ⟨17, .straight,
      [⟨"_38", .use (.move "(_30 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_29", .use (.move "_38" .other)⟩],
      ["conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'594, (alloc::borrow::Cow<'588, bald_args_common::CommonArgs<'589>, bald_args_common::CommonArgs<'589>>, bald_args_elf::ElfArgs)>] _38 -> bb18 (unwind: bb65)"]⟩,
    ⟨18, .straight, [],
      ["conditional_drop[core::ops::control_flow::ControlFlow::{impl core::marker::Destruct for core::ops::control_flow::ControlFlow<B, C>}::drop_glue<'634, core::result::Result<!, anyhow::Error>, core::option::Option<(alloc::borrow::Cow<'628, bald_args_common::CommonArgs<'629>, bald_args_common::CommonArgs<'629>>, bald_args_elf::ElfArgs)>>] _30 -> bb19 (unwind: bb55)"]⟩,
    ⟨19, .tag "(*_39)" (optTag scripted),
      [⟨"_39", .other "&_29"⟩], []⟩,
    ⟨46, .straight, [], []⟩,
    ⟨47, .straight,
      [⟨"_58", .other "&(*_2)"⟩,
      ⟨"_60", .other "&_29"⟩,
      ⟨"_59", .call "core::option::{core::option::Option<T>}::as_ref" (moves [60])⟩], []⟩,
    ⟨48, .straight,
      [⟨"_57", .call "bald_args_script::{bald_args_script::LinkConfiguration<'_1, 'arg>}::scripted_view" (moves [58,59])⟩], []⟩,
    ⟨49, .straight,
      [⟨"_63", .other "&(*_5)"⟩,
      ⟨"_62", .call "bald_input_load::{bald_input_load::InputContext<'a>}::cache_recorder" (moves [63])⟩], []⟩,
    ⟨50, .straight,
      [⟨"_65", .other "&(*_57.elf).script.script_sections"⟩,
      ⟨"_64", .call "core::option::{core::option::Option<T>}::as_deref" (moves [65])⟩], []⟩,
    ⟨51, .straight,
      [⟨"_61", .call "bald_fast_relink_probe::veto_rename_for_script" (moves [62,64])⟩], []⟩,
    ⟨52, .straight,
      [⟨"_66", .use (.move "_29" .other)⟩,
      ⟨"_0", .construct "core::result::Result<core::option::Option<(alloc::borrow::Cow<'924, bald_args_common::CommonArgs<'925>, bald_args_common::CommonArgs<'926>>, bald_args_elf::ElfArgs)>, anyhow::Error>" (some 0) (moves [66])⟩],
      ["conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'963, (alloc::borrow::Cow<'957, bald_args_common::CommonArgs<'958>, bald_args_common::CommonArgs<'958>>, bald_args_elf::ElfArgs)>] _66 -> bb53 (unwind: bb55)"]⟩,
    ⟨53, .straight, [],
      ["conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'1005, (alloc::borrow::Cow<'999, bald_args_common::CommonArgs<'1000>, bald_args_common::CommonArgs<'1000>>, bald_args_elf::ElfArgs)>] _29 -> bb54 (unwind: bb71)"]⟩,
    ⟨54, .straight, [], []⟩,
    ⟨62, .straight, [], []⟩]

def scriptedPath (t : Table) : Bool :=
  walk fn_scripted t 0 none [
    ⟨0, .straight,
      [⟨"_3", .use (.copy "_2" .other)⟩,
      ⟨"_5", .other "&(*_1)"⟩,
      ⟨"_4", .construct "bald_args_script::{bald_args_script::LinkConfiguration<'_1, 'arg>}::scripted_view::{closure}<'174, '175, '176, '177, '178, '179, '180, '181, '182>" none (moves [5])⟩,
      ⟨"_6", .construct "bald_args_script::{bald_args_script::LinkConfiguration<'_1, 'arg>}::scripted_view::{closure#1}<'183, '184, '185, '186, '187, '188, '189, '190, '191>" none []⟩,
      ⟨"_0", .call "core::option::{core::option::Option<T>}::map_or_else" (moves [3,4,6])⟩], []⟩,
    ⟨1, .straight, [], []⟩]

def unchangedPath (t : Table) : Bool :=
  walk fn_unchanged t 0 none [
    ⟨0, .straight,
      [⟨"_3", .other "&(*_1._0)"⟩,
      ⟨"_0", .call "bald_args_script::{bald_args_script::LinkConfiguration<'_1, 'arg>}::view" (moves [3])⟩], []⟩,
    ⟨1, .straight, [], []⟩]

def viewPath (t : Table) : Bool :=
  walk fn_view t 0 none [
    ⟨0, .straight,
      [⟨"_2", .other "&(*(*_1).common)"⟩,
      ⟨"_3", .other "&(*(*_1).elf)"⟩,
      ⟨"_0", .construct "bald_args_elf::LinkArgs<'28, '29>" none (moves [2,3])⟩], []⟩]

end LinkReference.Equivalence.DriverDriveImplicit
