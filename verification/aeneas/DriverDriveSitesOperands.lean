import DriverDriveSitesGraph

/-! Ordered operand certificates for the normal blocks. Each check fixes
the actual successor or discriminant too, so a shortcut around a move is
detectable. Numbers in moves denote MIR locals, in argument order.
Keep the full closure identities, including the pinned region numbers.
scripts and implied only need selected local call and return sites. -/
namespace LinkReference.Equivalence.DriverDriveSites
open Aeneas.Control Control_bald_elf_driver

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Data

private def moves (ns : List Nat) : List Arg := ns.map fun n => .move ("_" ++ toString n) .other
private def mv (n : Nat) : Rhs := .use (.move ("_" ++ toString n) .other)

private def check (p : Program) (t : Table) (i : Nat) (e : Exit) (row : List Write) : Bool :=
  decide ((p[i]?.join.map Block.exit) = some e) && decide (t.row? i = some row)

def fullRows (p : Program) (t : Table) : Bool :=
  check p t 0 (.jump 1) [⟨"_9", .other "&(*_3)"⟩,
      ⟨"_8", .call "bald_args_script::{bald_args_script::LinkConfiguration<'_1, 'arg>}::view" (moves [9])⟩] &&
  check p t 1 (.jump 2) [⟨"_7", .other "&_8"⟩,
      ⟨"_10", .use (.copy "(*_2).input_context" .other)⟩,
      ⟨"_11", .use (.copy "(*_2).output_transaction" .other)⟩,
      ⟨"_12", .use (.copy "(*_2).execution.runtime" .other)⟩,
      ⟨"_14", .other "&two-phase-mut (*_4)"⟩,
      ⟨"_16", .other "&bald_elf_driver::link_full::{promoted_const} with_metadata(const 7usize)"⟩,
      ⟨"_15", .other "&(*_16) with_metadata(read _16.metadata)"⟩,
      ⟨"_13", .call "bald_timing::{bald_timing::Timer}::phase" (moves [14,15])⟩] &&
  check p t 2 (.jump 3) [⟨"_17", .call "bald_memory_advice::metadata_pages" [(.bool true)]⟩] &&
  check p t 3 (.switch (.value "move _18") [("true", 4), ("false", 18)] none) [⟨"_18", .use (.copy "(*(*_7).elf).linking.incremental" .bool)⟩] &&
  check p t 18 (.jump 19) [⟨"_38", .other "&(*_10)"⟩,
      ⟨"_39", .other "&(*_7)"⟩,
      ⟨"_40", .use (.copy "_5" .other)⟩,
      ⟨"_37", .call "bald_elf_driver::configure_parse" (moves [38,39,40])⟩] &&
  check p t 19 (.jump 20) [⟨"_43", .use (.copy "_6" .bool)⟩,
      ⟨"_45", .other "&(*_1)"⟩,
      ⟨"_46", .other "&(*_10)"⟩,
      ⟨"_44", .construct "bald_elf_driver::link_full::{closure#1}<'866, '867, '868, '869, '870, '871, '872, '873, '874, '875, '876, '877>" none
        (moves [45,46])⟩,
      ⟨"_42", .call "core::bool::{bool}::then" [(.move "_43" .bool), (.move "_44" .other)]⟩] &&
  check p t 20 (.jump 21) [⟨"_41", .call "core::option::{core::option::Option<core::option::Option<T>>}::flatten" (moves [42])⟩] &&
  check p t 21 (.jump 22) [⟨"_47", .call "rayon_core::current_num_threads" []⟩] &&
  check p t 22 (.jump 23) [⟨"_49", .other "&(*_10)"⟩,
      ⟨"_50", .other "&(*_7)"⟩,
      ⟨"_51", .other "&(*_11)"⟩,
      ⟨"_52", .other "&_12"⟩,
      ⟨"_53", .other "&_5"⟩,
      ⟨"_54", .other "&_47"⟩,
      ⟨"_48", .construct "bald_elf_driver::link_full::{closure#2}<'1093, '1094, '1095, '1096, '1097, '1098, '1099, '1100, '1101, '1102, '1103, '1104, '1105, '1106, '1107, '1108, '1109, '1110>" none
        (moves [49,50,51,52,53,54])⟩,
      ⟨"_57", .other "&(*(*_7).common).inputs"⟩,
      ⟨"_56", .call "alloc::vec::{alloc::vec::Vec<T>}::len" (moves [57])⟩] &&
  check p t 23 (.jump 24) [⟨"_55", .call "bald_elf_memory::defer_layout_prepopulate" [(.move "_56" .usize)]⟩] &&
  check p t 24 (.switch (.value "move _59") [("true", 25), ("false", 26)] none) [⟨"_59", .use (.copy "_55" .bool)⟩] &&
  check p t 26 (.jump 27) [⟨"_62", .other "&_48"⟩,
      ⟨"_63", .construct "()" none []⟩,
      ⟨"_61", .call "bald_elf_driver::link_full::{impl core::ops::function::Fn<(), core::result::Result<core::option::Option<bald_output_prepopulate::LayoutPrepopulate>, anyhow::Error>> for bald_elf_driver::link_full::{closure#2}<'arg, 'link, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14, '_15, '_16, '_17>}::call"
        (moves [62,63])⟩] &&
  check p t 27 (.jump 28) [⟨"_60", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" (moves [61])⟩] &&
  check p t 28 (.switch (.variant "_60") [("core::ops::control_flow::ControlFlow::Continue", 29), ("core::ops::control_flow::ControlFlow::Break", 164)] none) [] &&
  check p t 29 (.jump 30) [⟨"_66", .use (.move "(_60 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_58", mv 66⟩] &&
  check p t 30 (.jump 31) [] &&
  check p t 31 (.jump 32) [] &&
  check p t 32 (.jump 33) [⟨"_68", .other "&_12.primed_sizes"⟩,
      ⟨"_69", .other "&(*(*_7).common)"⟩,
      ⟨"_67", .construct "bald_elf_driver::link_full::{closure#3}<'1360, '1361, '1362, '1363, '1364, '1365, '1366, '1367, '1368, '1369, '1370, '1371, '1372>" none
        (moves [68,69])⟩,
      ⟨"_73", .other "&(*_1)"⟩,
      ⟨"_74", .other "&(*_10)"⟩,
      ⟨"_75", .other "&(*_7)"⟩,
      ⟨"_76", .use (.copy "_5.prefer_known_len" .bool)⟩,
      ⟨"_79", .other "&_67"⟩,
      ⟨"_78", .other "&(*_79)"⟩,
      ⟨"_77", .other "unsize_cast<&'1389 (dyn core::ops::function::Fn<(usize,), core::option::Option<u64>> + core::marker::Sync + '1390), &bald_elf_driver::link_full::{impl core::ops::function::Fn<(usize,), core::option::Option<u64>> for bald_elf_driver::link_full::{closure#3}<'arg, 'link, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12>}::{vtable}<'1456, '1457, '1458, '1459, '1460, '1461, '1462, '1463, '1464, '1465, '1466, '1467, '1468>>(move _78)"⟩,
      ⟨"_72", .call "bald_elf_driver_inputs::expand_inputs" [(.move "_73" .other), (.move "_74" .other), (.move "_75" .other), (.move "_76" .bool), (.move "_77" .other)]⟩] &&
  check p t 33 (.jump 34) [⟨"_71", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" (moves [72])⟩] &&
  check p t 34 (.switch (.variant "_71") [("core::ops::control_flow::ControlFlow::Continue", 35), ("core::ops::control_flow::ControlFlow::Break", 149)] none) [] &&
  check p t 35 (.jump 36) [⟨"_82", .use (.move "(_71 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_70", mv 82⟩] &&
  check p t 36 (.jump 37) [] &&
  check p t 37 (.switch (.value "move _83") [("true", 38), ("false", 60)] none) [⟨"_83", .use (.copy "_55" .bool)⟩] &&
  check p t 60 (.jump 61) [⟨"_93", .other "&two-phase-mut (*_4)"⟩,
      ⟨"_95", .other "&bald_elf_driver::link_full::{promoted_const#1} with_metadata(const 6usize)"⟩,
      ⟨"_94", .other "&(*_95) with_metadata(read _95.metadata)"⟩,
      ⟨"_92", .call "bald_timing::{bald_timing::Timer}::phase" (moves [93,94])⟩] &&
  check p t 61 (.jump 62) [⟨"_99", .other "&(*_10)"⟩,
      ⟨"_100", .other "&two-phase-mut (*_3)"⟩,
      ⟨"_102", .other "&mut _70"⟩,
      ⟨"_101", .other "&two-phase-mut (*_102)"⟩,
      ⟨"_103", .other "&(*_11)"⟩,
      ⟨"_105", .other "&mut _58"⟩,
      ⟨"_104", .other "&two-phase-mut (*_105)"⟩,
      ⟨"_98", .call "bald_elf_driver::apply_expanded_scripts" (moves [99,100,101,103,104])⟩] &&
  check p t 62 (.jump 63) [⟨"_97", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" (moves [98])⟩] &&
  check p t 63 (.switch (.variant "_97") [("core::ops::control_flow::ControlFlow::Continue", 64), ("core::ops::control_flow::ControlFlow::Break", 133)] none) [] &&
  check p t 64 (.jump 65) [⟨"_108", .use (.move "(_97 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_96", mv 108⟩] &&
  check p t 65 (.jump 66) [] &&
  check p t 66 (.jump 67) [⟨"_111", .other "&(*_3)"⟩,
      ⟨"_110", .call "bald_args_script::{bald_args_script::LinkConfiguration<'_1, 'arg>}::view" (moves [111])⟩] &&
  check p t 67 (.jump 68) [⟨"_109", .other "&_110"⟩,
      ⟨"_114", .other "&_96"⟩,
      ⟨"_113", .call "core::option::{core::option::Option<T>}::as_ref" (moves [114])⟩] &&
  check p t 68 (.jump 69) [⟨"_115", .construct "bald_elf_driver::link_full::{closure#4}<'1966, '1967, '1968, '1969, '1970, '1971, '1972, '1973, '1974, '1975, '1976, '1977, '1978>" none
        []⟩,
      ⟨"_112", .call "core::option::{core::option::Option<T>}::map" (moves [113,115])⟩] &&
  check p t 69 (.jump 70) [⟨"_118", .other "&_112"⟩,
      ⟨"_117", .call "core::option::{core::option::Option<T>}::as_ref" (moves [118])⟩] &&
  check p t 70 (.jump 71) [⟨"_119", .other "&(*_109)"⟩,
      ⟨"_116", .call "core::option::{core::option::Option<T>}::unwrap_or" (moves [117,119])⟩] &&
  check p t 71 (.jump 72) [⟨"_120", .use (.move "_70.units" .other)⟩,
      ⟨"_123", .other "&(*_1)"⟩,
      ⟨"_124", .other "&(*_10)"⟩,
      ⟨"_125", .other "&(*_116)"⟩,
      ⟨"_127", .other "&mut _120"⟩,
      ⟨"_126", .other "&two-phase-mut (*_127)"⟩,
      ⟨"_122", .call "bald_elf_driver::append_implied_inputs" (moves [123,124,125,126])⟩] &&
  check p t 72 (.jump 73) [⟨"_121", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" (moves [122])⟩] &&
  check p t 73 (.switch (.variant "_121") [("core::ops::control_flow::ControlFlow::Continue", 74), ("core::ops::control_flow::ControlFlow::Break", 115)] none) [] &&
  check p t 74 (.jump 75) [⟨"_130", .use (.copy "(_121 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩] &&
  check p t 75 (.jump 76) [⟨"_134", .other "&_12"⟩,
      ⟨"_133", .other "&(*_134)"⟩,
      ⟨"_135", .other "&(*_116)"⟩,
      ⟨"_136", .use (.copy "_70.object_bytes" .u64)⟩,
      ⟨"_132", .call "bald_elf_driver::transcoded_workers" [(.move "_133" .other), (.move "_135" .other), (.move "_136" .u64)]⟩] &&
  check p t 76 (.jump 77) [⟨"_138", .other "&_12.workers"⟩,
      ⟨"_139", .other "&(*(*_116).common)"⟩,
      ⟨"_140", .other "&(*(*_116).elf)"⟩,
      ⟨"_141", .other "&_47"⟩,
      ⟨"_142", .other "&_120"⟩,
      ⟨"_143", .other "&_70.object_bytes"⟩,
      ⟨"_137", .construct "bald_elf_driver::link_full::{closure#5}<'2404, '2405, '2406, '2407, '2408, '2409, '2410, '2411, '2412, '2413, '2414, '2415, '2416, '2417, '2418, '2419>" none
        (moves [138,139,140,141,142,143])⟩,
      ⟨"_131", .call "core::option::{core::option::Option<T>}::or_else" (moves [132,137])⟩] &&
  check p t 77 (.switch (.variant "_131") [("core::option::Option::Some", 78)] (some 103)) [⟨"_145", .other "&(*_2)"⟩,
      ⟨"_146", .other "&(*_116)"⟩,
      ⟨"_147", .other "&uniq (*_4)"⟩,
      ⟨"_148", .other "&_70.input_positions"⟩,
      ⟨"_144", .construct "bald_elf_driver::link_full::{closure#6}<'2682, '2683, '2684, '2685, '2686, '2687, '2688, '2689, '2690, '2691, '2692, '2693, '2694, '2695, '2696, '2697, '2698>" none
        (moves [145,146,147,120,148,58])⟩] &&
  check p t 103 (.jump 104) [⟨"_162", mv 144⟩,
      ⟨"_164", .other "&(*_1)"⟩,
      ⟨"_163", .construct "()<&'2702 bald_par::Par>" none (moves [164])⟩,
      ⟨"_0", .call "bald_elf_driver::link_full::{impl core::ops::function::FnOnce<(&'_17 bald_par::Par,), core::result::Result<(), anyhow::Error>> for bald_elf_driver::link_full::{closure#6}<'arg, 'link, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14, '_15, '_16>}::call_once"
        (moves [162,163])⟩] &&
  check p t 104 (.jump 105) [] &&
  check p t 105 (.jump 106) [] &&
  check p t 106 (.jump 107) [] &&
  check p t 107 (.jump 108) [] &&
  check p t 108 (.jump 109) [] &&
  check p t 109 (.jump 110) [] &&
  check p t 110 (.jump 169) [] &&
  check p t 115 (.jump 116) [⟨"_128", .use (.move "(_121 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_129", mv 128⟩,
      ⟨"_0", .call "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual"
        (moves [129])⟩] &&
  check p t 116 (.jump 117) [] &&
  check p t 117 (.jump 118) [] &&
  check p t 118 (.jump 119) [] &&
  check p t 119 (.jump 120) [] &&
  check p t 120 (.jump 137) [] &&
  check p t 133 (.jump 134) [⟨"_106", .use (.move "(_97 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_107", mv 106⟩,
      ⟨"_0", .call "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual"
        (moves [107])⟩] &&
  check p t 134 (.jump 135) [] &&
  check p t 135 (.jump 136) [] &&
  check p t 136 (.jump 137) [] &&
  check p t 137 (.jump 138) [] &&
  check p t 138 (.jump 153) [] &&
  check p t 149 (.jump 150) [⟨"_80", .use (.move "(_71 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_81", mv 80⟩,
      ⟨"_0", .call "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual"
        (moves [81])⟩] &&
  check p t 150 (.jump 151) [] &&
  check p t 151 (.jump 152) [] &&
  check p t 152 (.jump 153) [] &&
  check p t 153 (.jump 168) [] &&
  check p t 164 (.jump 165) [⟨"_64", .use (.move "(_60 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_65", mv 64⟩,
      ⟨"_0", .call "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual"
        (moves [65])⟩] &&
  check p t 165 (.jump 166) [] &&
  check p t 166 (.jump 167) [] &&
  check p t 167 (.jump 168) [] &&
  check p t 168 (.jump 169) [] &&
  check p t 169 .ret []

theorem fullOperands : fullRows fn_full data_fn_full = true := by decide +kernel
#print axioms fullOperands

def fullExpandedRows (p : Program) (t : Table) : Bool :=
  check p t 0 (.jump 1) [⟨"_3", .use (.move "_2.0" .other)⟩,
      ⟨"_4", .other "&(*_3)"⟩,
      ⟨"_5", .other "&(*_1._0)"⟩,
      ⟨"_6", .other "&(*_1._1)"⟩,
      ⟨"_7", .other "&two-phase-mut (*_1._2)"⟩,
      ⟨"_9", .use (.move "_1._3" .other)⟩,
      ⟨"_13", .other "&(*_1._4)"⟩,
      ⟨"_12", .other "&(*_13)"⟩,
      ⟨"_11", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" (moves [12])⟩] &&
  check p t 1 (.jump 2) [⟨"_10", .other "&(*_11) with_metadata(read _11.metadata)"⟩,
      ⟨"_8", .construct "()<alloc::vec::Vec<bald_input_types::RawInput<'73>>, &'74 [u32]>" none (moves [9,10])⟩] &&
  check p t 2 (.jump 3) [⟨"_14", .use (.move "_1._5" .other)⟩,
      ⟨"_15", .construct "core::option::Option<usize>" (some 0) []⟩,
      ⟨"_0", .call "bald_elf_driver::link_expanded" (moves [4,5,6,7,8,14,15])⟩] &&
  check p t 3 (.jump 4) [] &&
  check p t 4 .ret []

theorem fullExpandedOperands : fullExpandedRows fn_fullExpanded data_fn_fullExpanded = true := by decide +kernel
#print axioms fullExpandedOperands

def expandedRows (p : Program) (t : Table) : Bool :=
  check p t 0 (.jump 1) [⟨"_8", .use (.copy "(*_2).input_context" .other)⟩,
      ⟨"_9", .use (.copy "(*_2).diagnostics" .other)⟩,
      ⟨"_10", .use (.copy "(*_2).output_transaction" .other)⟩,
      ⟨"_11", .call "alloc::vec::{alloc::vec::Vec<T>}::new" []⟩] &&
  check p t 1 (.jump 2) [⟨"_15", .other "&(*_8)"⟩,
      ⟨"_14", .call "bald_input_load::{bald_input_load::InputContext<'a>}::storage" (moves [15])⟩] &&
  check p t 2 (.jump 3) [⟨"_13", .other "&(*_14)"⟩,
      ⟨"_12", .call "bald_input_storage::{bald_input_storage::LinkStorage}::overlap_debug" (moves [13])⟩] &&
  check p t 3 (.switch (.value "move _12") [("true", 4), ("false", 26)] none) [] &&
  check p t 26 (.jump 27) [] &&
  check p t 27 (.jump 28) [⟨"_39", .other "&_11"⟩,
      ⟨"_38", .call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" (moves [39])⟩] &&
  check p t 28 (.switch (.value "move _38") [("true", 29), ("false", 30)] none) [] &&
  check p t 29 (.jump 33) [⟨"_74", .use (.read "bald_elf_driver::link_expanded::{promoted_const}<'511, '512, '513, '514, '515, '516, '517, '518, '519>" .other)⟩,
      ⟨"_41", .other "&(*_74)"⟩,
      ⟨"_40", .other "&(*_41)"⟩,
      ⟨"_37", .other "unsize_cast<&'527 [(&'528 bald_input_types::ObjectFile<'529>, u32)], 0usize>(move _40)"⟩] &&
  check p t 33 (.jump 34) [⟨"_49", .other "&(*_8)"⟩,
      ⟨"_50", .other "&(*_9)"⟩,
      ⟨"_51", .other "&(*_10)"⟩,
      ⟨"_52", .other "&(*_3)"⟩,
      ⟨"_53", .other "&uniq (*_4)"⟩,
      ⟨"_54", .other "&(*_37) with_metadata(read _37.metadata)"⟩,
      ⟨"_55", .other "&_7"⟩,
      ⟨"_56", .other "&(*_2)"⟩,
      ⟨"_48", .construct "bald_elf_driver::link_expanded::{closure#2}<'543, '544, '545, '546, '547, '548, '549, '550, '551, '552, '553, '554, '555, '556, '557, '558, '559, '560, '561, '562, '563, '564, '565, '566, '567, '568>" none
        (moves [49,50,51,52,53,5,6,54,55,56])⟩,
      ⟨"_58", .other "&(*_37) with_metadata(read _37.metadata)"⟩,
      ⟨"_57", .call "core::slice::{[T]}::is_empty" (moves [58])⟩] &&
  check p t 34 (.switch (.value "move _57") [("true", 35), ("false", 39)] none) [] &&
  check p t 35 (.jump 36) [⟨"_59", mv 48⟩,
      ⟨"_61", .other "&(*_1)"⟩,
      ⟨"_60", .construct "()<&'893 bald_par::Par>" none (moves [61])⟩,
      ⟨"_0", .call "bald_elf_driver::link_expanded::{impl core::ops::function::FnOnce<(&'_26 bald_par::Par,), core::result::Result<(), anyhow::Error>> for bald_elf_driver::link_expanded::{closure#2}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14, '_15, '_16, '_17, '_18, '_19, '_20, '_21, '_22, '_23, '_24, '_25>}::call_once"
        (moves [59,60])⟩] &&
  check p t 36 (.jump 52) [] &&
  check p t 52 (.jump 53) [] &&
  check p t 53 (.jump 54) [] &&
  check p t 54 (.jump 55) [] &&
  check p t 55 (.jump 70) [] &&
  check p t 70 .ret []

theorem expandedOperands : expandedRows fn_expanded data_fn_expanded = true := by decide +kernel
#print axioms expandedOperands

def expandedRunRows (p : Program) (t : Table) : Bool :=
  check p t 0 (.jump 1) [⟨"_3", .use (.move "_2.0" .other)⟩,
      ⟨"_7", .other "&(*_3)"⟩,
      ⟨"_8", .other "&(*_1._0)"⟩,
      ⟨"_9", .other "&(*_1._1)"⟩,
      ⟨"_10", .other "&(*_1._2)"⟩,
      ⟨"_11", .other "&(*_1._3)"⟩,
      ⟨"_12", .other "&two-phase-mut (*_1._4)"⟩,
      ⟨"_13", .use (.move "_1._5" .other)⟩,
      ⟨"_14", .use (.move "_1._6" .other)⟩,
      ⟨"_6", .call "bald_elf_prepare::prepare_link_expanded" (moves [7,8,9,10,11,12,13,14])⟩] &&
  check p t 1 (.jump 2) [⟨"_5", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" (moves [6])⟩] &&
  check p t 2 (.switch (.variant "_5") [("core::ops::control_flow::ControlFlow::Continue", 3), ("core::ops::control_flow::ControlFlow::Break", 15)] none) [] &&
  check p t 3 (.jump 4) [⟨"_17", .use (.move "(_5 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_4", mv 17⟩] &&
  check p t 4 (.jump 5) [] &&
  check p t 5 (.jump 6) [⟨"_18", .other "&(*_1._7) with_metadata(read _1._7.metadata)"⟩,
      ⟨"_4.debug_inputs", mv 18⟩,
      ⟨"_19", .use (.copy "(*_1._8)" .other)⟩,
      ⟨"_4.write_workers", mv 19⟩,
      ⟨"_21", .other "&(*_3)"⟩,
      ⟨"_22", .other "&(*_1._0)"⟩,
      ⟨"_23", .other "&(*_1._1)"⟩,
      ⟨"_24", .other "&(*_1._2)"⟩,
      ⟨"_25", .other "&(*_1._3)"⟩,
      ⟨"_26", .other "&two-phase-mut (*_1._4)"⟩,
      ⟨"_27", .use (.copy "(*_1._9).execution.layout_tuning" .other)⟩,
      ⟨"_28", mv 4⟩,
      ⟨"_20", .call "bald_elf_finish::finish_link_expanded" (moves [21,22,23,24,25,26,27,28])⟩] &&
  check p t 6 (.jump 7) [⟨"_30", .other "&(*_1._0)"⟩,
      ⟨"_31", .other "&(*_1._3)"⟩,
      ⟨"_29", .construct "bald_elf_driver::link_expanded::{closure#2}::{closure}<'383, '384, '385, '386, '387, '388, '389, '390, '391, '392, '393, '394, '395, '396, '397, '398, '399, '400, '401, '402, '403, '404, '405, '406, '407, '408, '409, '410, '411, '412, '413, '414>" none
        (moves [30,31])⟩,
      ⟨"_0", .call "core::result::{core::result::Result<T, E>}::map_err" (moves [20,29])⟩] &&
  check p t 7 (.jump 8) [] &&
  check p t 8 (.jump 19) [] &&
  check p t 15 (.jump 16) [⟨"_15", .use (.move "(_5 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_16", mv 15⟩,
      ⟨"_0", .call "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual"
        (moves [16])⟩] &&
  check p t 16 (.jump 17) [] &&
  check p t 17 (.jump 18) [] &&
  check p t 18 (.jump 19) [] &&
  check p t 19 .ret []

theorem expandedRunOperands : expandedRunRows fn_expandedRun data_fn_expandedRun = true := by decide +kernel
#print axioms expandedRunOperands

def locateRows (p : Program) (t : Table) : Bool :=
  check p t 6 (.switch (.variant "_19") [("core::option::Option::Some", 7)] (some 98)) [] &&
  check p t 98 (.jump 99) [⟨"_0", mv 1⟩] &&
  check p t 99 (.jump 100) [] &&
  check p t 100 (.jump 101) [] &&
  check p t 101 .ret []

theorem locateOperands : locateRows fn_locate data_fn_locate = true := by decide +kernel
#print axioms locateOperands

def scriptsRows (p : Program) (t : Table) : Bool :=
  check p t 14 (.jump 15) [⟨"_31", .other "&(*(*_2).common)"⟩,
      ⟨"_32", .other "&two-phase-mut (*(*_2).elf)"⟩,
      ⟨"_34", .other "&mut (*_3).scripts"⟩,
      ⟨"_33", .other "&two-phase-mut (*_34)"⟩,
      ⟨"_30", .call "bald_args_script::implicit_script_args_mut" (moves [31,32,33])⟩] &&
  check p t 15 (.jump 16) [⟨"_29", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" (moves [30])⟩] &&
  check p t 16 (.switch (.variant "_29") [("core::ops::control_flow::ControlFlow::Continue", 17), ("core::ops::control_flow::ControlFlow::Break", 57)] none) [] &&
  check p t 17 (.jump 18) [⟨"_37", .use (.move "(_29 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
      ⟨"_28", mv 37⟩] &&
  check p t 19 (.switch (.variant "(*_38)") [("core::option::Option::Some", 20)] (some 46)) [⟨"_38", .other "&_28"⟩] &&
  check p t 22 (.switch (.value "move _40") [("true", 23), ("false", 45)] none) [] &&
  check p t 23 (.jump 24) [⟨"_45", .construct "core::option::Option<bald_output_prepopulate::LayoutPrepopulate>" (some 0) []⟩] &&
  check p t 24 (.jump 25) [⟨"(*_5)", mv 45⟩] &&
  check p t 25 (.jump 26) [⟨"_48", .other "&(*_4)"⟩,
      ⟨"_52", .other "&(*(*_2).common).output"⟩,
      ⟨"_51", .other "&(*_52)"⟩,
      ⟨"_50", .call "std::path::{impl core::ops::deref::Deref<std::path::Path> for std::path::PathBuf}::deref" (moves [51])⟩] &&
  check p t 26 (.jump 27) [⟨"_49", .other "&(*_50) with_metadata(read _50.metadata)"⟩,
      ⟨"_47", .call "bald_output_io::{bald_output_io::OutputTransaction}::discard" (moves [48,49])⟩] &&
  check p t 27 (.jump 28) [⟨"_46", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" (moves [47])⟩] &&
  check p t 28 (.switch (.variant "_46") [("core::ops::control_flow::ControlFlow::Continue", 29), ("core::ops::control_flow::ControlFlow::Break", 31)] none) [] &&
  check p t 31 (.jump 32) [⟨"_53", .use (.move "(_46 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_54", mv 53⟩,
      ⟨"_0", .call "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual"
        (moves [54])⟩] &&
  check p t 52 (.jump 53) [⟨"_66", mv 28⟩,
      ⟨"_0", .construct "core::result::Result<core::option::Option<(alloc::borrow::Cow<'1230, bald_args_common::CommonArgs<'1231>, bald_args_common::CommonArgs<'1232>>, bald_args_elf::ElfArgs)>, anyhow::Error>" (some 0) (moves [66])⟩] &&
  check p t 57 (.jump 58) [⟨"_35", .use (.move "(_29 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_36", mv 35⟩,
      ⟨"_0", .call "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual"
        (moves [36])⟩]

theorem scriptsOperands : scriptsRows fn_scripts data_fn_scripts = true := by decide +kernel
#print axioms scriptsOperands

def impliedRows (p : Program) (t : Table) : Bool :=
  check p t 0 (.jump 1) [⟨"_6", .use (.copy "(*(*_3).elf).output_kind" .other)⟩,
      ⟨"_5", .call "bald_args_elf::{bald_args_elf::OutputKind}::is_relocatable" (moves [6])⟩] &&
  check p t 1 (.switch (.value "move _5") [("true", 2), ("false", 3)] none) [] &&
  check p t 3 (.jump 4) [⟨"_9", .other "&(*_1)"⟩,
      ⟨"_12", .other "&(*_2)"⟩,
      ⟨"_11", .call "bald_input_load::{bald_input_load::InputContext<'a>}::storage" (moves [12])⟩] &&
  check p t 4 (.jump 5) [⟨"_10", .other "&(*_11)"⟩,
      ⟨"_13", .other "&two-phase-mut (*_4)"⟩,
      ⟨"_8", .call "bald_ppc64_save_restore::append_member" (moves [9,10,13])⟩] &&
  check p t 5 (.jump 6) [⟨"_7", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" (moves [8])⟩] &&
  check p t 6 (.switch (.variant "_7") [("core::ops::control_flow::ControlFlow::Continue", 7), ("core::ops::control_flow::ControlFlow::Break", 10)] none) [] &&
  check p t 9 (.jump 14) [⟨"_17", .construct "()" none []⟩,
      ⟨"_0", .construct "core::result::Result<(), anyhow::Error>" (some 0) (moves [17])⟩] &&
  check p t 10 (.jump 11) [⟨"_14", .use (.move "(_7 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)⟩,
      ⟨"_15", mv 14⟩,
      ⟨"_0", .call "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual"
        (moves [15])⟩]

theorem impliedOperands : impliedRows fn_implied data_fn_implied = true := by decide +kernel
#print axioms impliedOperands

def startRows (p : Program) (t : Table) : Bool :=
  check p t 0 (.jump 1) [⟨"_3", .other "&(*(*_1)._0)"⟩,
      ⟨"_4", .other "&(*(*_1)._1)"⟩,
      ⟨"_5", .other "&(*(*_1)._2)"⟩,
      ⟨"_6", .use (.copy "(*(*_1)._3)" .other)⟩,
      ⟨"_7", .use (.copy "(*(*_1)._4)" .other)⟩,
      ⟨"_8", .use (.copy "(*(*_1)._5)" .usize)⟩,
      ⟨"_0", .call "bald_elf_driver::prepopulate_full_link" [(.move "_3" .other), (.move "_4" .other), (.move "_5" .other), (.move "_6" .other), (.move "_7" .other), (.move "_8" .usize)]⟩] &&
  check p t 1 .ret []

theorem startOperands : startRows fn_start data_fn_start = true := by decide +kernel
#print axioms startOperands

def mapErrorRows (p : Program) (t : Table) : Bool :=
  check p t 0 (.jump 1) [⟨"_3", .use (.move "_2.0" .other)⟩,
      ⟨"_4", mv 3⟩,
      ⟨"_5", .other "&(*_1._0)"⟩,
      ⟨"_6", .other "&(*_1._1)"⟩,
      ⟨"_0", .call "bald_elf_driver::script_errors::locate" (moves [4,5,6])⟩] &&
  check p t 1 (.jump 2) [] &&
  check p t 2 .ret []

theorem mapErrorOperands : mapErrorRows fn_mapError data_fn_mapError = true := by decide +kernel
#print axioms mapErrorOperands

end LinkReference.Equivalence.DriverDriveSites
