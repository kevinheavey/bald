import DriverResolutionStateControl
import Control_bald_elf_prepare
import Control_bald_link_lto_plugin
import Control_bald_performance_policy

/-! The two scans are split at Iterator::next. Repeat the object back
edge for each direct object, then take the exhausted edge. No plugin,
fat object, script, version script, dependency, ICF or GC. The path
begins after successful native input preparation. Trait calls and
library results use their normal discriminants. -/
namespace bald_undefined_diagnose.DriverQuietLto
open Aeneas.Control DriverResolutionState
open Control_bald_elf_prepare Control_bald_link_lto_plugin Control_bald_performance_policy
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def initialFlagsPCs : List Nat :=
  List.range' 107 6

theorem initialFlags : walk fn_prepare.toList (fun _ => none) 112 6 107 = some initialFlagsPCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def objectStepPCs : List Nat :=
  [112,113,1041,1042,1047]

def objectStepPick : Test → Option Choice
  | .variant "_224" => some (.arm "core::option::Option::Some")
  | .variant "(*_227)" => some (.arm "bald_input_types::RawInput::Object")
  | _ => none

theorem objectStep : walk fn_prepare.toList objectStepPick 1047 5 112 = some objectStepPCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def noPluginPCs : List Nat :=
  [112,113,114,116] ++
    List.range' 140 18 ++
    List.range' 181 4 ++
    List.range' 193 14 ++
    List.range' 220 5 ++
    [247,248,250,251,252,253] ++
    List.range' 534 16

def noPluginPick : Test → Option Choice
  | .variant "_224" | .variant "_332" => some (.arm "core::option::Option::None")
  | .value "move _234" | .value "move _235" | .value "move _266"
  | .value "move _267" | .value "move _268" | .value "move _319"
  | .value "move _320" | .value "move _359" | .value "move _369"
  | .value "move _370" | .value "move _388" | .value "move _401" => some (.arm "false")
  | .variant "_252" | .variant "_705" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | .value "move _300" => some (.arm "true")
  | _ => none

theorem noPlugin : walk fn_prepare.toList noPluginPick 549 67 112 = some noPluginPCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def defaultObjectsPCs : List Nat :=
  List.range' 549 9 ++
    List.range' 566 6 ++
    [619] ++
    List.range' 625 8 ++
    [634,635,636,639,640,642,643,644,646,647,648,649] ++
    List.range' 652 21 ++
    List.range' 674 11 ++
    List.range' 698 7 ++
    [719,720,721]

def defaultObjectsPick : Test → Option Choice
  | .variant "(*_742)" | .variant "_353" | .variant "(*_844)" => some .other
  | .value "move _877" | .value "move _879" | .value "move _882"
  | .value "move _889" | .value "move _893" | .value "move _965"
  | .value "move _991" => some (.arm "false")
  | .value "move _1027" => some (.arm "true")
  | _ => none

theorem defaultObjects : walk fn_prepare.toList defaultObjectsPick 721 78 549 = some defaultObjectsPCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def countStepPCs : List Nat :=
  [721,722,940,943]

def countStepPick : Test → Option Choice
  | .variant "_1068" => some (.arm "core::option::Option::Some")
  | .variant "(*_1071)" => some (.arm "bald_input_types::RawInput::Object")
  | _ => none

theorem countStep : walk fn_prepare.toList countStepPick 943 4 721 = some countStepPCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def materializePCs : List Nat :=
  List.range' 721 6 ++
    List.range' 758 15

def materializePick : Test → Option Choice
  | .variant "_1068" => some (.arm "core::option::Option::None")
  | .value "move _1079" | .value "move _1078" => some (.arm "false")
  | .variant "_1107" | .variant "_1125"
  | .variant "_1106" | .variant "_1124" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | _ => none

theorem materialize : walk fn_prepare.toList materializePick 772 21 721 = some materializePCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def noReplacementPCs : List Nat :=
  List.range' 772 10 ++
    [794,795,796] ++
    List.range' 817 43 ++
    [1119]

def noReplacementPick : Test → Option Choice
  | .variant "_1144.0" | .variant "_1143.0" | .variant "_398.metadata" => some .other
  | _ => none

theorem noReplacement : walk fn_prepare.toList noReplacementPick 1119 57 772 = some noReplacementPCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def objectsDefaultPCs : List Nat :=
  List.range' 0 5

theorem objectsDefault : walk fn_objects.toList (fun _ => none) 4 5 0 = some objectsDefaultPCs := by
  simp only [fn_objects]
  rfl

def belowThresholdPCs : List Nat :=
  [0,2,3]

def belowThresholdPick : Test → Option Choice
  | .value "move _4" => some (.arm "false")
  | _ => none

theorem belowThreshold : walk fn_direct.toList belowThresholdPick 3 3 0 = some belowThresholdPCs := by
  simp only [fn_direct]
  rfl

theorem metadataDefault :
    instructions fn_objects.toList 2 = [.call "_3" "core::option::{impl core::default::Default for core::option::Option<T>}::default<alloc::boxed::Box<bald_link_lto_plugin::generated::Metadata<'7>>>()"] ∧
    instructions fn_objects.toList 3 = [.assign "_0" "bald_link_lto_plugin::generated::Objects { start: move _1, count: move _2, metadata: move _3 }"] := by
  simp only [fn_objects]
  exact ⟨rfl,rfl⟩

theorem captureWhenEnabled :
    instructions fn_capture.toList 0 = [.assign "_3" "copy _2",
      .assign "_5" "&(*_1) with_metadata(read _1.metadata)",
      .assign "_4" "bald_elf_prepare::positions::capture::{closure} { _0: move _5 }",
      .call "_0" "core::bool::{bool}::then<alloc::vec::Vec<(u8, usize, u32, usize)>, bald_elf_prepare::positions::capture::{closure}<'45, '46, '47, '48>>[bald_elf_prepare::positions::capture::{impl core::ops::function::FnOnce<(), alloc::vec::Vec<(u8, usize, u32, usize)>> for bald_elf_prepare::positions::capture::{closure}<'_0, '_1, '_2, '_3>}<'45, '46, '47, '48>, {built_in impl core::marker::Destruct for bald_elf_prepare::positions::capture::{closure}<'45, '46, '47, '48>}](move _3, move _4)"] := by
  simp only [fn_capture]
  rfl

theorem memberTest :
    instructions fn_direct.toList 0 = [.assign "_5" "copy _2",
      .assign "_6" "copy _1.direct_raw_min_members",
      .assign "_4" "move _5 >= move _6"] ∧
    instructions fn_direct.toList 2 = [.assign "_0" "const false"] := by
  simp only [fn_direct]
  exact ⟨rfl,rfl⟩

theorem scan :
    instructions fn_prepare.toList 108 = [.assign "_218" "(move _219, const false, const false)"] ∧
    instructions fn_prepare.toList 109 = [.assign "_215" "move _218.0",
      .assign "_216" "copy _218.1",
      .assign "_217" "copy _218.2"] ∧
    instructions fn_prepare.toList 110 = [.assign "_221" "&_203",
      .call "_220" "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter<'10239, bald_input_types::RawInput<'10240>, alloc::alloc::Global>(move _221)"] ∧
    instructions fn_prepare.toList 111 = [.assign "_222" "move _220"] ∧
    instructions fn_prepare.toList 112 = [.assign "_226" "&mut _222",
      .assign "_225" "&two-phase-mut (*_226)",
      .call "_224" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next<'10267, '10273, bald_input_types::RawInput<'10268>>(move _225)"] ∧
    instructions fn_prepare.toList 1041 = [.assign "_227" "copy (_224 as variant core::option::Option::Some)._0"] ∧
    instructions fn_prepare.toList 1042 = [.assign "_223" "()"] ∧
    instructions fn_prepare.toList 1047 = [] := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem nativeSelection :
    instructions fn_prepare.toList 149 = [.assign "_266" "copy (*_39).fat_lto_objects"] ∧
    instructions fn_prepare.toList 150 = [.assign "_267" "copy (*_39).ld_lld"] ∧
    instructions fn_prepare.toList 193 = [.assign "_319" "copy _216"] ∧
    instructions fn_prepare.toList 206 = [.assign "_354" "&(*_355) with_metadata(read _355.metadata)",
      .assign "_359" "copy _216"] ∧
    instructions fn_prepare.toList 220 = [.assign "_358" "const false"] ∧
    instructions fn_prepare.toList 221 = [.call "_353" "bald_elf_prepare::positions::capture<'12145, '12146>(move _354, move _358)"] ∧
    instructions fn_prepare.toList 253 = [.assign "_401" "copy _216"] ∧
    instructions fn_prepare.toList 540 = [.call "_718" "bald_link_lto_plugin::generated::{impl core::default::Default for bald_link_lto_plugin::generated::Objects<'link>}::default<'19548>()"] ∧
    instructions fn_prepare.toList 542 = [.assign "_400" "bald_link_lto::RunOutput { provenance: move _714, raw_inputs: move _715, plugin: move _716, excluded_symbols: move _717, lto_objects: move _718, trace: move _719 }"] ∧
    instructions fn_prepare.toList 549 = [.assign "_394" "move _400.provenance",
      .assign "_395" "move _400.raw_inputs",
      .assign "_396" "move _400.plugin",
      .assign "_397" "move _400.excluded_symbols",
      .assign "_398" "move _400.lto_objects",
      .assign "_399" "move _400.trace"] ∧
    instructions fn_prepare.toList 557 = [.assign "_742" "&_398.metadata"] ∧
    instructions fn_prepare.toList 571 = [] := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem count :
    (instructions fn_prepare.toList 719 = [.assign "_1064" "(const 0usize, const false)",
      .assign "_1062" "copy _1064.0",
      .assign "_1063" "copy _1064.1",
      .assign "_1066" "&_395",
      .call "_1065" "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter<'79167, bald_input_types::RawInput<'79168>, alloc::alloc::Global>(move _1066)"] ∧
    instructions fn_prepare.toList 720 = [.assign "_1067" "move _1065"] ∧
    instructions fn_prepare.toList 721 = [.assign "_1070" "&mut _1067",
      .assign "_1069" "&two-phase-mut (*_1070)",
      .call "_1068" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next<'82039, '82045, bald_input_types::RawInput<'82040>>(move _1069)"] ∧
    instructions fn_prepare.toList 940 = [.assign "_1071" "copy (_1068 as variant core::option::Option::Some)._0"] ∧
    instructions fn_prepare.toList 943 = [] ∧
    instructions fn_prepare.toList 725 = [.assign "_1080" "copy _1062",
      .assign "_1081" "copy _1063",
      .call "_1079" "bald_performance_policy::extraction::{bald_performance_policy::extraction::ExtractionPolicy}::direct_raw_members(read bald_performance_policy::extraction::PRODUCTION, move _1080, move _1081)"]) ∨
    (instructions fn_prepare.toList 719 = [.assign "_1064" "(const 0usize, const false)",
      .assign "_1062" "copy _1064.0",
      .assign "_1063" "copy _1064.1",
      .assign "_1066" "&_395",
      .call "_1065" "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter<'79167, bald_input_types::RawInput<'79168>, alloc::alloc::Global>(move _1066)"] ∧
    instructions fn_prepare.toList 720 = [.assign "_1067" "move _1065"] ∧
    instructions fn_prepare.toList 721 = [.assign "_1070" "&mut _1067",
      .assign "_1069" "&two-phase-mut (*_1070)",
      .call "_1068" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next<'82039, '82045, bald_input_types::RawInput<'82040>>(move _1069)"] ∧
    instructions fn_prepare.toList 940 = [.assign "_1071" "copy (_1068 as variant core::option::Option::Some)._0"] ∧
    instructions fn_prepare.toList 943 = [] ∧
    instructions fn_prepare.toList 725 = [.assign "_1079" "copy _1062",
      .assign "_1080" "copy _1063",
      .call "_1078" "bald_performance_policy::extraction::{bald_performance_policy::extraction::ExtractionPolicy}::direct_raw_members(read bald_performance_policy::extraction::PRODUCTION, move _1079, move _1080)"]) := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  first | exact .inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem loaded :
    (instructions fn_prepare.toList 760 = [.call "_1108" "bald_input_materialize::materialize_partial<'95294, '95295>(move _1109, move _1110, move _1113, move _1114, move _1115)"] ∧
    instructions fn_prepare.toList 769 = [.assign "_1133" "&(*_4)",
      .assign "_1134" "move _862",
      .assign "_1135" "&two-phase-mut (*_6)",
      .assign "_1136" "move _1104",
      .assign "_1137" "move _396",
      .assign "_1138" "move _397",
      .assign "_1139" "move _8",
      .call "_1126" "bald_elf_archive_prepare::prepare_loaded<'95580, '95581, '95582, '95583, '95584>(move _1127, move _1128, move _1131, move _1133, move _1134, move _1135, move _1136, move _1137, move _1138, move _1139)"] ∧
    instructions fn_prepare.toList 770 = [.call "_1125" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<bald_elf_driver_state::PreparedLink<'95592>, anyhow::Error>(move _1126)"] ∧
    instructions fn_prepare.toList 772 = [.assign "_1142" "move (_1125 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      .assign "_1124" "move _1142"] ∧
    instructions fn_prepare.toList 775 = [.assign "_1124.unclaimed_ir" "move _1143"] ∧
    instructions fn_prepare.toList 776 = [.assign "_1078" "move _1124"] ∧
    instructions fn_prepare.toList 780 = [.assign "_1145" "move _1073",
      .assign "_1146" "&mut _1078.cross_ref_indices",
      .assign "_1144" "(move _1145, move _1146)"] ∧
    instructions fn_prepare.toList 796 = [.mention "_ = _398.metadata"]) ∨
    (instructions fn_prepare.toList 760 = [.call "_1107" "bald_input_materialize::materialize_partial<'95294, '95295>(move _1108, move _1109, move _1112, move _1113, move _1114)"] ∧
    instructions fn_prepare.toList 769 = [.assign "_1132" "&(*_4)",
      .assign "_1133" "move _862",
      .assign "_1134" "&two-phase-mut (*_6)",
      .assign "_1135" "move _1103",
      .assign "_1136" "move _396",
      .assign "_1137" "move _397",
      .assign "_1138" "move _8",
      .call "_1125" "bald_elf_archive_prepare::prepare_loaded<'95580, '95581, '95582, '95583, '95584>(move _1126, move _1127, move _1130, move _1132, move _1133, move _1134, move _1135, move _1136, move _1137, move _1138)"] ∧
    instructions fn_prepare.toList 770 = [.call "_1124" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<bald_elf_driver_state::PreparedLink<'95592>, anyhow::Error>(move _1125)"] ∧
    instructions fn_prepare.toList 772 = [.assign "_1141" "move (_1124 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      .assign "_1123" "move _1141"] ∧
    instructions fn_prepare.toList 775 = [.assign "_1123.unclaimed_ir" "move _1142"] ∧
    instructions fn_prepare.toList 776 = [.assign "_1077" "move _1123"] ∧
    instructions fn_prepare.toList 780 = [.assign "_1144" "move _1072",
      .assign "_1145" "&mut _1077.cross_ref_indices",
      .assign "_1143" "(move _1144, move _1145)"] ∧
    instructions fn_prepare.toList 796 = [.mention "_ = _398.metadata"]) := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  first | exact .inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem recorded :
    (instructions fn_prepare.toList 818 = [.assign "_1167" "&(*_1168)",
      .assign "_1170" "&(*_5)",
      .assign "_1172" "&mut _1078",
      .assign "_1171" "&two-phase-mut (*_1172)",
      .assign "_1176" "&_76",
      .assign "_1175" "&(*_1176)",
      .call "_1174" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'95678, (alloc::vec::Vec<u8>, usize, bool), alloc::alloc::Global>(move _1175)"] ∧
    instructions fn_prepare.toList 820 = [.assign "_1177" "&(*_1178) with_metadata(read _1178.metadata)",
      .assign "_1181" "&(*_55) with_metadata(read _55.metadata)",
      .assign "_1183" "&_761",
      .assign "_1182" "&(*_1183)",
      .call "_1166" "bald_elf_prepare::early::record<'95752, '95753, '95754, '95755, '95756, '95757, '95758, '95759, '95760, '95761>(move _1167, move _1170, move _1171, move _1173, move _1177, move _1181, move _1182)"] ∧
    instructions fn_prepare.toList 821 = [.assign "_1185" "&(*_1)",
      .assign "_1186" "&(*_2)",
      .assign "_1187" "&(*_5)",
      .assign "_1189" "move _251",
      .assign "_1190" "move _730",
      .assign "_1191" "move _990",
      .assign "_1192" "move _1026",
      .assign "_1193" "move _134",
      .assign "_1188" "bald_elf_driver_state::PreparedLink { lld_symbol_names: move _1193, lld_member_names: move _1078.lld_member_names, lto_undefined: move _1078.lto_undefined, lto_ir: move _1078.lto_ir, lto_definitions: move _1190, lazy_definitions: move _1191, lazy_default_versions: move _1192, script_provided: move _1078.script_provided, early_defined: move _1078.early_defined, undefined: move _1078.undefined, archive_counts: move _1078.archive_counts, archive_members: move _1078.archive_members, unclaimed_ir: move _1078.unclaimed_ir, files: move _1078.files, debug_inputs: copy _1078.debug_inputs, file_indices: move _1078.file_indices, dsos: move _1078.dsos, dso_indices: move _1078.dso_indices, load_order: move _1078.load_order, cross_ref_indices: move _1078.cross_ref_indices, needed: move _1189, merge_pipeline: move _1078.merge_pipeline, gc_pipeline: move _1078.gc_pipeline, lto: move _1078.lto, excluded_lto_symbols: move _1078.excluded_lto_symbols, layout_prepopulate: move _1078.layout_prepopulate, write_workers: copy _1078.write_workers, lazy_target: copy _1078.lazy_target }"] ∧
    instructions fn_prepare.toList 826 = [.call "_1184" "bald_elf_prepare::secure_gateway_veneers<'95928, '95929, '95930, '95931, '95932, '95933>(move _1185, move _1186, move _1187, move _1188)"] ∧
    instructions fn_prepare.toList 827 = [.assign "_1195" "&(*_5)",
      .assign "_1194" "bald_elf_prepare::prepare_link_expanded::{closure#45} { _0: move _1195 }",
      .call "_0" "core::result::{core::result::Result<T, E>}::and_then<bald_elf_driver_state::PreparedLink<'96050>, anyhow::Error, bald_elf_driver_state::PreparedLink<'96051>, bald_elf_prepare::prepare_link_expanded::{closure#45}<'96052, '96053, '96054, '96055, '96056, '96057, '96058, '96059, '96060, '96061, '96050, '96051, '96064, '96065, '96066>>[bald_elf_prepare::prepare_link_expanded::{impl core::ops::function::FnOnce<(bald_elf_driver_state::PreparedLink<'_10>,), core::result::Result<bald_elf_driver_state::PreparedLink<'_11>, anyhow::Error>> for bald_elf_prepare::prepare_link_expanded::{closure#45}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14>}<'96052, '96053, '96054, '96055, '96056, '96057, '96058, '96059, '96060, '96061, '96050, '96051, '96064, '96065, '96066>, {built_in impl core::marker::Destruct for bald_elf_prepare::prepare_link_expanded::{closure#45}<'96052, '96053, '96054, '96055, '96056, '96057, '96058, '96059, '96060, '96061, '96050, '96051, '96064, '96065, '96066>}](move _1184, move _1194)"]) ∨
    (instructions fn_prepare.toList 818 = [.assign "_1166" "&(*_1167)",
      .assign "_1169" "&(*_5)",
      .assign "_1171" "&mut _1077",
      .assign "_1170" "&two-phase-mut (*_1171)",
      .assign "_1175" "&_76",
      .assign "_1174" "&(*_1175)",
      .call "_1173" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'95678, (alloc::vec::Vec<u8>, usize, bool), alloc::alloc::Global>(move _1174)"] ∧
    instructions fn_prepare.toList 820 = [.assign "_1176" "&(*_1177) with_metadata(read _1177.metadata)",
      .assign "_1180" "&(*_55) with_metadata(read _55.metadata)",
      .assign "_1182" "&_761",
      .assign "_1181" "&(*_1182)",
      .call "_1165" "bald_elf_prepare::early::record<'95752, '95753, '95754, '95755, '95756, '95757, '95758, '95759, '95760, '95761>(move _1166, move _1169, move _1170, move _1172, move _1176, move _1180, move _1181)"] ∧
    instructions fn_prepare.toList 821 = [.assign "_1184" "&(*_1)",
      .assign "_1185" "&(*_2)",
      .assign "_1186" "&(*_5)",
      .assign "_1188" "move _251",
      .assign "_1189" "move _730",
      .assign "_1190" "move _990",
      .assign "_1191" "move _1026",
      .assign "_1192" "move _134",
      .assign "_1187" "bald_elf_driver_state::PreparedLink { lld_symbol_names: move _1192, lld_member_names: move _1077.lld_member_names, lto_undefined: move _1077.lto_undefined, lto_ir: move _1077.lto_ir, lto_definitions: move _1189, lazy_definitions: move _1190, lazy_default_versions: move _1191, script_provided: move _1077.script_provided, early_defined: move _1077.early_defined, undefined: move _1077.undefined, archive_counts: move _1077.archive_counts, archive_members: move _1077.archive_members, unclaimed_ir: move _1077.unclaimed_ir, files: move _1077.files, debug_inputs: copy _1077.debug_inputs, file_indices: move _1077.file_indices, dsos: move _1077.dsos, dso_indices: move _1077.dso_indices, load_order: move _1077.load_order, cross_ref_indices: move _1077.cross_ref_indices, needed: move _1188, merge_pipeline: move _1077.merge_pipeline, gc_pipeline: move _1077.gc_pipeline, lto: move _1077.lto, excluded_lto_symbols: move _1077.excluded_lto_symbols, layout_prepopulate: move _1077.layout_prepopulate, write_workers: copy _1077.write_workers, lazy_target: copy _1077.lazy_target }"] ∧
    instructions fn_prepare.toList 826 = [.call "_1183" "bald_elf_prepare::secure_gateway_veneers<'95928, '95929, '95930, '95931, '95932, '95933>(move _1184, move _1185, move _1186, move _1187)"] ∧
    instructions fn_prepare.toList 827 = [.assign "_1194" "&(*_5)",
      .assign "_1193" "bald_elf_prepare::prepare_link_expanded::{closure#45} { _0: move _1194 }",
      .call "_0" "core::result::{core::result::Result<T, E>}::and_then<bald_elf_driver_state::PreparedLink<'96050>, anyhow::Error, bald_elf_driver_state::PreparedLink<'96051>, bald_elf_prepare::prepare_link_expanded::{closure#45}<'96052, '96053, '96054, '96055, '96056, '96057, '96058, '96059, '96060, '96061, '96050, '96051, '96064, '96065, '96066>>[bald_elf_prepare::prepare_link_expanded::{impl core::ops::function::FnOnce<(bald_elf_driver_state::PreparedLink<'_10>,), core::result::Result<bald_elf_driver_state::PreparedLink<'_11>, anyhow::Error>> for bald_elf_prepare::prepare_link_expanded::{closure#45}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14>}<'96052, '96053, '96054, '96055, '96056, '96057, '96058, '96059, '96060, '96061, '96050, '96051, '96064, '96065, '96066>, {built_in impl core::marker::Destruct for bald_elf_prepare::prepare_link_expanded::{closure#45}<'96052, '96053, '96054, '96055, '96056, '96057, '96058, '96059, '96060, '96061, '96050, '96051, '96064, '96065, '96066>}](move _1183, move _1193)"]) := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  first | exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The only replacement sits behind metadata Some. The mutable
metadata iterator is behind captured original positions Some. -/
theorem branches :
    (fn_prepare.toList[571]?.join.map Block.exit) = some
      (.switch (.variant "_353") [("core::option::Option::Some",572)] (some 619)) ∧
    (fn_prepare.toList[796]?.join.map Block.exit) = some
      (.switch (.variant "_398.metadata") [("core::option::Option::Some",797)] (some 817)) ∧
    ((instructions fn_prepare.toList 805).head? = some (.assign "_1078.lto_undefined" "move _1165") ∨
      (instructions fn_prepare.toList 805).head? = some (.assign "_1077.lto_undefined" "move _1164")) ∧
    (fn_prepare.toList[1047]?.join.map Block.exit) = some (.jump 112) ∧
    (fn_prepare.toList[943]?.join.map Block.exit) = some (.jump 721) := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  first | exact .inl rfl | exact .inr rfl

#print axioms initialFlags
#print axioms objectStep
#print axioms noPlugin
#print axioms defaultObjects
#print axioms countStep
#print axioms materialize
#print axioms noReplacement
#print axioms objectsDefault
#print axioms belowThreshold
#print axioms metadataDefault
#print axioms captureWhenEnabled
#print axioms memberTest
#print axioms scan
#print axioms nativeSelection
#print axioms count
#print axioms loaded
#print axioms recorded
#print axioms branches
end bald_undefined_diagnose.DriverQuietLto
