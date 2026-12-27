import DriverInputGroupsCaller
import Observe

/-! Run with lean --run against each generated control tree. Supplement
the kernel-checked path languages with checks on the operands of calls
and assignments. Reject changed edges even with all labels preserved. -/
open Aeneas.Control Control_bald_input Control_bald_input_expansion_group
open Control_bald_input_expansion_units
open LinkReference.Equivalence.DriverProductionRoot.Groups

private def inputs : IO Unit := do
  Observe.require fn_mode [(1,"_19 = &(*_3)"),(1,"_23 = copy _7"),(1,"::open_groups"),
    (1,"move _23, const false"),(5,"_11 = move _14.ranks"),(5,"_12 = move _14.groups")]
  Observe.require fn_groups [(0,"_12 = &(*_3)"),(0,"_14 = copy _7"),(0,"::unwrap_or"),
    (0,"move _14, const 0u32"),(1,"_11 ← bald_input_rank::scan_ranks"),(1,"move _12, move _13"),
    (20,"_63 = &(*_3)"),(20,"_64 = &_11"),(20,"closure#4} { _0: move _63, _1: move _64"),
    (25,"== const 1usize"),(28,"start: const 0usize"),(28,"&_62"),(29,"_81 ← "),
    (34,"::LARGEST_FIRST_INPUTS"),(35,"&_62"),(35,"_81 ← bald_input_largest_first::largest_first"),
    (38,"start: const 0usize"),(39,"&_62"),(39,"::map_par"),(40,"_81 ← "),
    (45,"_118 = core::option::Option::None"),(48,"&mut _81"),(49,"::iter_mut"),(50,"::enumerate")]
  Observe.require fn_one [(0,"_4 = noretag move _2.1"),(0,"_8 = copy _4"),
    (0,"_7 = &(*(*_1)._0)[copy _8]"),(0,"_11 = &(*(*_1)._1)"),(0,"_12 = copy _4"),
    (0,"_10 ← "),(0,"::index<"),(0,"move _11, move _12"),(1,"_9 = &(*_10)"),
    (1,"_6 = (move _7, move _9)"),(7,"_26 = copy _6"),(7,"_29 = copy _4"),
    (7,"(move _25, move _26, move _27, move _29)"),(7,"closure#2}"),
    (11,"_36 = copy _4"),(11,"_37 = copy _4"),(11,"remap_position: move _37"),
    (11,"_39 = copy _20.binary"),(17,"_58 = copy _20.rank"),(17,"_57 = &mut _58"),
    (17,"_0 ← bald_input::expand_path"),(17,"const 0u32, move _56")]
  Observe.require fn_via [(0,"_7 = copy _4.0"),(0,"_8 = copy _4.1"),(0,"_13 = copy _7"),
    (0,"_14 = copy _8"),(0,"_15 = copy _6"),(0,"_12 = (move _13, move _14, move _15)"),
    (0,"::resolve_input"),(0,"move _12, move _16")]
  Observe.require fn_resolve [(0,"_7 = copy (*_4.1)"),(120,"_163 = copy (*_6).binary"),
    (120,"_164 = copy (*_6).lazy"),(120,"_166 = copy _7"),(126,"rank: move _166"),
    (126,"binary: move _163, lazy: move _164"),(126,"Result::Ok { _0: move _157")]

private def handoff : IO Unit := do
  Observe.require fn_path [(26,"_34 = copy _2.lazy"),(26,"_35 = copy _2.rank"),
    (85,"::detect_kind"),(87,"_145 = copy _34"),(89,"_156 = copy _35"),
    (90,"::expand_object"),(90,"move _155, move _156, move _157")]
  Observe.require fn_object [(7,"_31 = copy _6"),(7,"_30 = (const 0u32, move _31)"),
    (7,"::eager_unit"),(7,"move _29, move _30"),(13,"RawGroup::One")]
  Observe.require fn_eager [(0,"_9 = copy _7.1"),(0,"_18 = copy _9"),(0,"_16 = (move _17, move _18)"),
    (0,"::eager_unit_at"),(0,"move _16, move _19")]
  Observe.require fn_stamp [(0,"_10 = copy _7.1"),(0,"::parse_object_or_lto"),
    (22,"_27 = copy (*_24).origin"),(22,"_26 ← "),(22,"::with_archive_name_len(move _27, move _28)"),
    (23,"_29 = copy _10"),(23,"_25 ← "),(23,"::with_rank(move _26, move _29)"),
    (24,"(*_24).origin = move _25"),(24,"RawInput::Object")]
  Observe.require fn_groups [(189,"_135 = move (_131 as variant core::option::Option::Some)._0.1"),
    (189,"::is_none"),(193,"::is_some_and"),(197,"_147 = copy _118"),(197,"::filter"),
    (204,"(*_135) = move _155"),(217,"::input_target"),(218,"::or"),(219,"_118 = move _194"),
    (222,"::script_memory"),(255,"::is_ok"),(260,"_215 = const false"),
    (267,"_216 = const false"),(272,"::partition_point"),(273,"::is_none"),
    (275,"== const 0usize"),(298,"(*_135) = move _268"),(79,"_311 = core::option::Option::None"),
    (79,"&mut _81"),(80,"::new"),(153,"_371 = move _11"),(153,"_372 = move _81"),
    (153,"_373 = move _311"),(153,"OpenedGroups { ranks: move _371, groups: move _372, literal_bindings: move _373 }")]
  Observe.require fn_target [(1,"_0 = core::option::Option::None")]
  Observe.require fn_literal [(4,"_0 = const false")]
  Observe.require fn_registered [(9,"_0 = const false")]
  Observe.require fn_registry [(2,"move _5 == move _7"),(7,"Result::Err"),(10,"::any"),(14,"::any"),
    (149,"Option::None"),(149,"Result::Ok")]
  Observe.require fn_mode [(225,"_103 = copy (_100 as variant core::option::Option::Some)._0.0"),
    (225,"::is_empty"),(236,"::lld"),(239,".script_applied"),(248,"_130 = const false"),
    (260,"_160 = &mut _11"),(260,"_161 = copy _103"),(260,"::index_mut"),(260,"move _160, move _161"),
    (261,"_158 = &mut (*_159)"),(261,"_157 = &two-phase-mut (*_158)"),(261,"::place<")]
  Observe.require fn_place [(0,"_7 = copy (*_3)"),(5,"(*_3) = move _8"),(7,"_18 = const 0u32"),
    (14,"_32 = copy _7"),(14,"::last_rank"),(15,"::place<"),(15,"move _32, move _33"),
    (23,"_41 = move _1"),(25,"::shifted"),(31,"::push_into")]
  Observe.require fn_last [(1,"_0 = const 0u32")]
  Observe.require fn_push [(1,"RawGroup::One)._0"),(1,"::push<")]

def main : IO Unit := do
  inputs
  handoff
  for (pc,success) in [(198,true),(258,true),(275,false)] do
    let changed ← Observe.swapped fn_groups pc
    if traces changed (row success) 60 == some [kept success] then
      throw (IO.userError s!"accepted reversed branch at bb{pc}")
  IO.println "open_groups operand checks and branch mutations passed"
