import Control_bald_args_script
import Control_bald_fast_relink_probe
import Control_bald_elf_driver

/-! Normal MIR path decoder for the empty-script case. Follow the actual
successor for each supplied value, including default variant arms. Check
all ordered writes (including empty rows) against Control.Data and permit
only the indicated temporary drops in addition to assignments and calls.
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
  drops : List String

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
          (t.row? r.pc).any (·.all framed) && b.ops.filterMap extra == r.drops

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
      [⟨"_11", .other "&(*_3).scripts"⟩,
      ⟨"_10", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" (moves [11])⟩], []⟩,
    ⟨1, .straight,
      [⟨"_9", .other "&(*_10) with_metadata(read _10.metadata)"⟩,
      ⟨"_8", .call "core::slice::{[T]}::iter" (moves [9])⟩], []⟩,
    ⟨2, .straight,
      [⟨"_7", .other "&two-phase-mut _8"⟩,
      ⟨"_12", .construct "bald_elf_driver::apply_expanded_scripts::{closure}<'268, '269, '270, '271, '272, '273, '274, '275, '276, '277>" none []⟩,
      ⟨"_6", .call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any" (moves [7,12])⟩], []⟩,
    ⟨3, .flag "move _6" version, [], []⟩,
    ⟨7, .straight, [], []⟩,
    ⟨8, .straight,
      [⟨"_22", .other "&(*_3).scripts"⟩,
      ⟨"_21", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" (moves [22])⟩], []⟩,
    ⟨9, .straight,
      [⟨"_20", .other "&(*_21) with_metadata(read _21.metadata)"⟩,
      ⟨"_19", .call "core::slice::{[T]}::iter" (moves [20])⟩], []⟩,
    ⟨10, .straight,
      [⟨"_18", .other "&two-phase-mut _19"⟩,
      ⟨"_17", .call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any" [(.move "_18" .other), (.constant "const bald_input_script::{bald_input_script::ImplicitScript}::has_other_directives<'442>")]⟩], []⟩,
    ⟨11, .straight,
      [⟨"_26", .other "&(*_1)"⟩,
      ⟨"_25", .call "bald_input_load::{bald_input_load::InputContext<'a>}::cache_read" (moves [26])⟩], []⟩,
    ⟨12, .straight,
      [⟨"_24", .call "bald_input_cache_state::{bald_input_cache_state::CacheRead<'link>}::cache_path" (moves [25])⟩], []⟩,
    ⟨13, .straight,
      [⟨"_27", .use (.copy "_17" .bool)⟩,
      ⟨"_23", .call "bald_fast_relink_probe::mark_scripted" [(.move "_24" .other), (.move "_27" .bool)]⟩], []⟩,
    ⟨14, .straight,
      [⟨"_31", .other "&(*(*_2).common)"⟩,
      ⟨"_32", .other "&two-phase-mut (*(*_2).elf)"⟩,
      ⟨"_34", .other "&mut (*_3).scripts"⟩,
      ⟨"_33", .other "&two-phase-mut (*_34)"⟩,
      ⟨"_30", .call "bald_args_script::implicit_script_args_mut" (moves [31,32,33])⟩], []⟩,
    ⟨15, .straight,
      [⟨"_29", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" (moves [30])⟩], []⟩,
    ⟨16, .tag "_29" (tryTag ok), [], []⟩,
    ⟨17, .straight,
      [⟨"_37", .use (.move "(_29 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_28", .use (.move "_37" .other)⟩],
      ["conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'586, (alloc::borrow::Cow<'580, bald_args_common::CommonArgs<'581>, bald_args_common::CommonArgs<'581>>, bald_args_elf::ElfArgs)>] _37 -> bb18 (unwind: bb65)"]⟩,
    ⟨18, .straight, [],
      ["conditional_drop[core::ops::control_flow::ControlFlow::{impl core::marker::Destruct for core::ops::control_flow::ControlFlow<B, C>}::drop_glue<'626, core::result::Result<!, anyhow::Error>, core::option::Option<(alloc::borrow::Cow<'620, bald_args_common::CommonArgs<'621>, bald_args_common::CommonArgs<'621>>, bald_args_elf::ElfArgs)>>] _29 -> bb19 (unwind: bb55)"]⟩,
    ⟨19, .tag "(*_38)" (optTag scripted),
      [⟨"_38", .other "&_28"⟩], []⟩,
    ⟨46, .straight, [], []⟩,
    ⟨47, .straight,
      [⟨"_58", .other "&_28"⟩,
      ⟨"_57", .call "core::option::{core::option::Option<T>}::as_ref" (moves [58])⟩], []⟩,
    ⟨48, .straight,
      [⟨"_59", .other "&(*(*_2).elf)"⟩,
      ⟨"_60", .construct "bald_elf_driver::apply_expanded_scripts::{closure#1}<'869, '870, '871, '872, '873, '874, '875, '876, '877, '878, '879, '880, '881>" none []⟩,
      ⟨"_56", .call "core::option::{core::option::Option<T>}::map_or" (moves [57,59,60])⟩], []⟩,
    ⟨49, .straight,
      [⟨"_63", .other "&(*_1)"⟩,
      ⟨"_62", .call "bald_input_load::{bald_input_load::InputContext<'a>}::cache_recorder" (moves [63])⟩], []⟩,
    ⟨50, .straight,
      [⟨"_65", .other "&(*_56).script.script_sections"⟩,
      ⟨"_64", .call "core::option::{core::option::Option<T>}::as_deref" (moves [65])⟩], []⟩,
    ⟨51, .straight,
      [⟨"_61", .call "bald_fast_relink_probe::veto_rename_for_script" (moves [62,64])⟩], []⟩,
    ⟨52, .straight,
      [⟨"_66", .use (.move "_28" .other)⟩,
      ⟨"_0", .construct "core::result::Result<core::option::Option<(alloc::borrow::Cow<'1230, bald_args_common::CommonArgs<'1231>, bald_args_common::CommonArgs<'1232>>, bald_args_elf::ElfArgs)>, anyhow::Error>" (some 0) (moves [66])⟩],
      ["conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'1269, (alloc::borrow::Cow<'1263, bald_args_common::CommonArgs<'1264>, bald_args_common::CommonArgs<'1264>>, bald_args_elf::ElfArgs)>] _66 -> bb53 (unwind: bb55)"]⟩,
    ⟨53, .straight, [],
      ["conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'1311, (alloc::borrow::Cow<'1305, bald_args_common::CommonArgs<'1306>, bald_args_common::CommonArgs<'1306>>, bald_args_elf::ElfArgs)>] _28 -> bb54 (unwind: bb71)"]⟩,
    ⟨54, .straight, [], []⟩,
    ⟨62, .straight, [], []⟩]

def viewPath (t : Table) : Bool :=
  walk fn_view t 0 none [
    ⟨0, .straight,
      [⟨"_2", .other "&(*(*_1).common)"⟩,
      ⟨"_3", .other "&(*(*_1).elf)"⟩,
      ⟨"_0", .construct "bald_args_elf::LinkArgs<'28, '29>" none (moves [2,3])⟩], []⟩]

end LinkReference.Equivalence.DriverDriveImplicit
