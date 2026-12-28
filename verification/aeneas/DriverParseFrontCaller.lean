import ControlChunks
import Control_bald_args_parser

/-!
Normal ULLBC path in parse_options up to and including the call returning
`read`. Observe each assignment and call with its operands. Branch results
are inputs to this control observation. This does not execute opaque Rust
operations or interpret drop glue.
-/
namespace DriverParseFrontCaller
open Aeneas.Control Aeneas.Control.Data Control_bald_args_parser

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Follow normal edges with the specified switch operands and outcomes.
An unexpected test, missing block, or unused choice fails the observation. -/
private def walk (block : Nat → Option (Option Block)) (writes : Table) :
    Nat → Nat → List (Test × Bool) → Option (Nat × List Write)
  | 0, pc, [] => some (pc, [])
  | 0, _, _ => none
  | fuel + 1, pc, choices => do
    let some b ← block pc | none
    let row ← writes.row? pc
    let (next, rest) ← match b.exit, choices with
      | .jump n, cs => some (n, cs)
      | .switch test arms none, (expected, answer) :: cs => do
        guard (test = expected)
        let n ← arms.lookup (if answer then "true" else "false")
        some (n, cs)
      | _, _ => none
    let (last, tail) ← walk block writes fuel next rest
    some (last, row ++ tail)

def front (beforeParsing gnu : Bool) :=
  walk (fun i => fn_parse[i]?) data_fn_parse 23 0
    [(.value "move _40", beforeParsing), (.value "move _50", gnu)]

private def pages := chunks% fn_parse

private theorem read_eq : (fun i : Nat => fn_parse[i]?) = Observe.read pages := by
  funext i
  rw [Observe.at_block]
  rfl

theorem promotions :
    fn_searchEarly[0]? = some (some ⟨[
      .assign "_1" "bald_args_pe_gnu::ScriptSearch::BeforeParsing {  }",
      .assign "_0" "&_1"], .ret⟩) ∧
    fn_grammarGnu[0]? = some (some ⟨[
      .assign "_1" "bald_driver_options::Driver::Gnu {  }",
      .assign "_0" "&_1"], .ret⟩) := by
  exact ⟨rfl, rfl⟩

theorem before_fields :
    ((fn_parse[15]?).join.map Block.ops).bind List.head? = some (.assign "_33"
      "bald_args_plain::words::Before { incremental: move _34, chroot: move _35, file_remap: move _36, native_argv: move _38, lib_dirs: move _39, lld: move _45, gnu: move _46 }") := by
  rw [show fn_parse[15]? = Observe.read pages 15 from congrFun read_eq 15]
  rfl

/-- _12 is selected and _13 is the original words slice. _26 is the default state. -/
def driver : List Write :=
  [⟨"_8", .use (.copy "_1.0" .other)⟩,
   ⟨"_9", .use (.move "_1.1" .other)⟩,
   ⟨"_10", .use (.move "_2.0" .other)⟩,
   ⟨"_11", .use (.move "_2.1" .other)⟩,
   ⟨"_12", .use (.copy "_2.2" .other)⟩,
   ⟨"_13", .use (.copy "_7.0" .other)⟩,
   ⟨"_14", .use (.move "_7.1" .other)⟩,
   ⟨"_15", .use (.copy "_7.2" .other)⟩,
   ⟨"_17", .use (.copy "_12" .other)⟩,
   ⟨"_16", .call "bald_args_pe_gnu::{bald_args_pe_gnu::ParserDriver}::grammar" [(.move "_17" .other)]⟩,
   ⟨"_19", .use (.copy "_12" .other)⟩,
   ⟨"_18", .call "bald_args_parser::last_wins_grammar" [(.move "_19" .other)]⟩,
   ⟨"_21", .use (.copy "_12" .other)⟩,
   ⟨"_20", .call "bald_args_pe_gnu::{bald_args_pe_gnu::ParserDriver}::elf_lld_syntax" [(.move "_21" .other)]⟩,
   ⟨"_23", .use (.copy "_12" .other)⟩,
   ⟨"_22", .call "bald_args_pe_gnu::{bald_args_pe_gnu::ParserDriver}::is_pe" [(.move "_23" .other)]⟩,
   ⟨"_25", .use (.copy "_12" .other)⟩,
   ⟨"_24", .call "bald_args_pe_gnu::{bald_args_pe_gnu::ParserDriver}::lld_semantics" [(.move "_25" .other)]⟩,
   ⟨"_26", .call "bald_args_state::{impl core::default::Default for bald_args_state::ParseState<'arg>}::default" []⟩]

/-- Capture the directories closure but take Vec::new. _45 copies lld and _46 tests GNU. -/
def before : List Write :=
  [⟨"_28", .other "&_12"⟩,
   ⟨"_29", .other "&(*_13) with_metadata(read _13.metadata)"⟩,
   ⟨"_27", .construct "bald_args_parser::parse_options::{closure}<'2081, '2082, '2083, '2084, '2085, '2086, '2087, '2088, '2089, '2090>" none
     [(.move "_28" .other), (.move "_29" .other)]⟩,
   ⟨"_31", .use (.copy "_12" .other)⟩,
   ⟨"_30", .call "bald_args_pe_gnu::{bald_args_pe_gnu::ParserDriver}::script_search" [(.move "_31" .other)]⟩,
   ⟨"_32", .call "core::cell::once::{core::cell::once::OnceCell<T>}::new" []⟩,
   ⟨"_34", .use (.copy "_5" .other)⟩,
   ⟨"_35", .use (.move "_10" .other)⟩,
   ⟨"_37", .use (.move "_4" .other)⟩,
   ⟨"_36", .call "core::option::{core::option::Option<T>}::map"
     [(.move "_37" .other), (.constant "const bald_args_state::FileRemap")]⟩,
   ⟨"_38", .use (.move "_3" .other)⟩,
   ⟨"_41", .other "&_30"⟩,
   ⟨"_1397", .use (.read
     "bald_args_parser::parse_options::{promoted_const#30}<'2167, '2168, '2169, '2170, '2171, '2172, '2173>" .other)⟩,
   ⟨"_42", .other "&(*_1397)"⟩,
   ⟨"_40", .call "bald_args_pe_gnu::{impl core::cmp::PartialEq<bald_args_pe_gnu::ScriptSearch> for bald_args_pe_gnu::ScriptSearch}::eq"
     [(.move "_41" .other), (.move "_42" .other)]⟩,
   ⟨"_39", .call "alloc::vec::{alloc::vec::Vec<T>}::new" []⟩,
   ⟨"_45", .use (.copy "_24" .bool)⟩,
   ⟨"_47", .other "&_16"⟩,
   ⟨"_1396", .use (.read
     "bald_args_parser::parse_options::{promoted_const#29}<'2221, '2222, '2223, '2224, '2225, '2226, '2227>" .other)⟩,
   ⟨"_48", .other "&(*_1396)"⟩,
   ⟨"_46", .call "bald_driver_options::{impl core::cmp::PartialEq<bald_driver_options::Driver> for bald_driver_options::Driver}::eq"
     [(.move "_47" .other), (.move "_48" .other)]⟩,
   ⟨"_33", .construct "bald_args_plain::words::Before" none
     [(.move "_34" .other), (.move "_35" .other), (.move "_36" .other),
      (.move "_38" .other), (.move "_39" .other), (.move "_45" .bool), (.move "_46" .bool)]⟩]

/-- Deref the chroot. Slice _13 to _52 first, then _52 to _49. -/
def slices : List Write :=
  [⟨"_50", .use (.copy "_33.gnu" .bool)⟩,
   ⟨"_54", .other "&_33.chroot"⟩,
   ⟨"_53", .call "core::option::{core::option::Option<T>}::as_deref" [(.move "_54" .other)]⟩,
   ⟨"_55", .other "&(*_13) with_metadata(read _13.metadata)"⟩,
   ⟨"_52", .call "bald_args_script_files::symbols::before_symbols" [(.move "_53" .other), (.move "_55" .other)]⟩,
   ⟨"_51", .other "&(*_52) with_metadata(read _52.metadata)"⟩,
   ⟨"_49", .call "bald_args_pe_gnu::switch::before_ambiguous" [(.move "_51" .other)]⟩]

/-- Pass state, Before and _49 to start, binding the read count to _57. -/
def start : List Write :=
  [⟨"_59", .other "&mut _26"⟩,
   ⟨"_58", .other "&two-phase-mut (*_59)"⟩,
   ⟨"_60", .use (.move "_33" .other)⟩,
   ⟨"_61", .other "&(*_49) with_metadata(read _49.metadata)"⟩,
   ⟨"_57", .call "bald_args_plain::words::start"
     [(.move "_58" .other), (.move "_60" .other), (.move "_61" .other)]⟩]

/-- Every write and call on the selected path, in order, stopping at bb26. -/
theorem gnu_path : front false true = some (26, driver ++ before ++ slices ++ start) := by
  unfold front
  rw [read_eq]
  rfl

/-- Neither taking the directory branch nor bypassing the slicers can
produce the same trace. -/
theorem gnu_path_iff (early gnu : Bool) :
    front early gnu = some (26, driver ++ before ++ slices ++ start) ↔
      early = false ∧ gnu = true := by
  constructor
  · intro h
    have stop : (front early gnu).map Prod.fst = some 26 :=
      congrArg (Option.map Prod.fst) h
    unfold front at stop
    rw [read_eq] at stop
    cases early <;> cases gnu <;>
      first | exact ⟨rfl, rfl⟩ | exact False.elim ((by decide : ¬ _) stop)
  · rintro ⟨rfl, rfl⟩
    exact gnu_path

#print axioms gnu_path_iff
#print axioms promotions
#print axioms before_fields
#print axioms gnu_path

end DriverParseFrontCaller
