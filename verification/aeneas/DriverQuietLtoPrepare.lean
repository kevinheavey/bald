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
  [112,113,1036,1037,1042]

def objectStepPick : Test → Option Choice
  | .variant "_224" => some (.arm "core::option::Option::Some")
  | .variant "(*_227)" => some (.arm "bald_input_types::RawInput::Object")
  | _ => none

theorem objectStep : walk fn_prepare.toList objectStepPick 1042 5 112 = some objectStepPCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def noPluginPCs : List Nat :=
  [112,113,114,116] ++
    List.range' 140 12 ++
    List.range' 155 9 ++
    List.range' 187 15 ++
    List.range' 215 5 ++
    [242,243,245,246,247,248] ++
    List.range' 529 16

def noPluginPick : Test → Option Choice
  | .variant "_224" | .variant "_323" => some (.arm "core::option::Option::None")
  | .value "move _234" | .value "move _235" | .value "move _276"
  | .value "move _277" | .value "move _278" | .value "move _310"
  | .value "move _311" | .value "move _350" | .value "move _360"
  | .value "move _361" | .value "move _379" | .value "move _392" => some (.arm "false")
  | .variant "_252" | .variant "_696" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | .value "move _266" => some (.arm "true")
  | _ => none

theorem noPlugin : walk fn_prepare.toList noPluginPick 544 67 112 = some noPluginPCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def defaultObjectsPCs : List Nat :=
  List.range' 544 9 ++
    List.range' 561 6 ++
    [614] ++
    List.range' 620 8 ++
    [629,630,631,634,635,637,638,639,641,642,643,644] ++
    List.range' 647 21 ++
    List.range' 669 11 ++
    List.range' 693 7 ++
    [714,715,716]

def defaultObjectsPick : Test → Option Choice
  | .variant "(*_733)" | .variant "_344" | .variant "(*_835)" => some .other
  | .value "move _868" | .value "move _870" | .value "move _873"
  | .value "move _880" | .value "move _884" | .value "move _956"
  | .value "move _982" => some (.arm "false")
  | .value "move _1018" => some (.arm "true")
  | _ => none

theorem defaultObjects : walk fn_prepare.toList defaultObjectsPick 716 78 544 = some defaultObjectsPCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def countStepPCs : List Nat :=
  [716,717,935,938]

def countStepPick : Test → Option Choice
  | .variant "_1059" => some (.arm "core::option::Option::Some")
  | .variant "(*_1062)" => some (.arm "bald_input_types::RawInput::Object")
  | _ => none

theorem countStep : walk fn_prepare.toList countStepPick 938 4 716 = some countStepPCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def materializePCs : List Nat :=
  List.range' 716 6 ++
    List.range' 753 15

def materializePick : Test → Option Choice
  | .variant "_1059" => some (.arm "core::option::Option::None")
  | .value "move _1070" | .value "move _1069" => some (.arm "false")
  | .variant "_1098" | .variant "_1116"
  | .variant "_1097" | .variant "_1115" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | _ => none

theorem materialize : walk fn_prepare.toList materializePick 767 21 716 = some materializePCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

def noReplacementPCs : List Nat :=
  List.range' 767 10 ++
    [789,790,791] ++
    List.range' 812 43 ++
    [1114]

def noReplacementPick : Test → Option Choice
  | .variant "_1135.0" | .variant "_1134.0" | .variant "_389.metadata" => some .other
  | _ => none

theorem noReplacement : walk fn_prepare.toList noReplacementPick 1114 57 767 = some noReplacementPCs := by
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
      .call "_220" "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter<'10226, bald_input_types::RawInput<'10227>, alloc::alloc::Global>(move _221)"] ∧
    instructions fn_prepare.toList 111 = [.assign "_222" "move _220"] ∧
    instructions fn_prepare.toList 112 = [.assign "_226" "&mut _222",
      .assign "_225" "&two-phase-mut (*_226)",
      .call "_224" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next<'10254, '10260, bald_input_types::RawInput<'10255>>(move _225)"] ∧
    instructions fn_prepare.toList 1036 = [.assign "_227" "copy (_224 as variant core::option::Option::Some)._0"] ∧
    instructions fn_prepare.toList 1037 = [.assign "_223" "()"] ∧
    instructions fn_prepare.toList 1042 = [] := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem nativeSelection :
    instructions fn_prepare.toList 155 = [.assign "_276" "copy (*_39).fat_lto_objects"] ∧
    instructions fn_prepare.toList 156 = [.assign "_277" "copy (*_39).ld_lld"] ∧
    instructions fn_prepare.toList 188 = [.assign "_310" "copy _216"] ∧
    instructions fn_prepare.toList 201 = [.assign "_345" "&(*_346) with_metadata(read _346.metadata)",
      .assign "_350" "copy _216"] ∧
    instructions fn_prepare.toList 215 = [.assign "_349" "const false"] ∧
    instructions fn_prepare.toList 216 = [.call "_344" "bald_elf_prepare::positions::capture<'11931, '11932>(move _345, move _349)"] ∧
    instructions fn_prepare.toList 248 = [.assign "_392" "copy _216"] ∧
    instructions fn_prepare.toList 535 = [.call "_709" "bald_link_lto_plugin::generated::{impl core::default::Default for bald_link_lto_plugin::generated::Objects<'link>}::default<'19511>()"] ∧
    instructions fn_prepare.toList 537 = [.assign "_391" "bald_link_lto::RunOutput { provenance: move _705, raw_inputs: move _706, plugin: move _707, excluded_symbols: move _708, lto_objects: move _709, trace: move _710 }"] ∧
    instructions fn_prepare.toList 544 = [.assign "_385" "move _391.provenance",
      .assign "_386" "move _391.raw_inputs",
      .assign "_387" "move _391.plugin",
      .assign "_388" "move _391.excluded_symbols",
      .assign "_389" "move _391.lto_objects",
      .assign "_390" "move _391.trace"] ∧
    instructions fn_prepare.toList 552 = [.assign "_733" "&_389.metadata"] ∧
    instructions fn_prepare.toList 566 = [] := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem count :
    (instructions fn_prepare.toList 714 = [.assign "_1055" "(const 0usize, const false)",
      .assign "_1053" "copy _1055.0",
      .assign "_1054" "copy _1055.1",
      .assign "_1057" "&_386",
      .call "_1056" "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter<'79130, bald_input_types::RawInput<'79131>, alloc::alloc::Global>(move _1057)"] ∧
    instructions fn_prepare.toList 715 = [.assign "_1058" "move _1056"] ∧
    instructions fn_prepare.toList 716 = [.assign "_1061" "&mut _1058",
      .assign "_1060" "&two-phase-mut (*_1061)",
      .call "_1059" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next<'82002, '82008, bald_input_types::RawInput<'82003>>(move _1060)"] ∧
    instructions fn_prepare.toList 935 = [.assign "_1062" "copy (_1059 as variant core::option::Option::Some)._0"] ∧
    instructions fn_prepare.toList 938 = [] ∧
    instructions fn_prepare.toList 720 = [.assign "_1071" "copy _1053",
      .assign "_1072" "copy _1054",
      .call "_1070" "bald_performance_policy::extraction::{bald_performance_policy::extraction::ExtractionPolicy}::direct_raw_members(read bald_performance_policy::extraction::PRODUCTION, move _1071, move _1072)"]) ∨
    (instructions fn_prepare.toList 714 = [.assign "_1055" "(const 0usize, const false)",
      .assign "_1053" "copy _1055.0",
      .assign "_1054" "copy _1055.1",
      .assign "_1057" "&_386",
      .call "_1056" "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter<'79130, bald_input_types::RawInput<'79131>, alloc::alloc::Global>(move _1057)"] ∧
    instructions fn_prepare.toList 715 = [.assign "_1058" "move _1056"] ∧
    instructions fn_prepare.toList 716 = [.assign "_1061" "&mut _1058",
      .assign "_1060" "&two-phase-mut (*_1061)",
      .call "_1059" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next<'82002, '82008, bald_input_types::RawInput<'82003>>(move _1060)"] ∧
    instructions fn_prepare.toList 935 = [.assign "_1062" "copy (_1059 as variant core::option::Option::Some)._0"] ∧
    instructions fn_prepare.toList 938 = [] ∧
    instructions fn_prepare.toList 720 = [.assign "_1070" "copy _1053",
      .assign "_1071" "copy _1054",
      .call "_1069" "bald_performance_policy::extraction::{bald_performance_policy::extraction::ExtractionPolicy}::direct_raw_members(read bald_performance_policy::extraction::PRODUCTION, move _1070, move _1071)"]) := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  first | exact .inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem loaded :
    (instructions fn_prepare.toList 755 = [.call "_1099" "bald_input_materialize::materialize_partial<'95257, '95258>(move _1100, move _1101, move _1104, move _1105, move _1106)"] ∧
    instructions fn_prepare.toList 764 = [.assign "_1124" "&(*_4)",
      .assign "_1125" "move _853",
      .assign "_1126" "&two-phase-mut (*_6)",
      .assign "_1127" "move _1095",
      .assign "_1128" "move _387",
      .assign "_1129" "move _388",
      .assign "_1130" "move _8",
      .call "_1117" "bald_elf_archive_prepare::prepare_loaded<'95543, '95544, '95545, '95546, '95547>(move _1118, move _1119, move _1122, move _1124, move _1125, move _1126, move _1127, move _1128, move _1129, move _1130)"] ∧
    instructions fn_prepare.toList 765 = [.call "_1116" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<bald_elf_driver_state::PreparedLink<'95555>, anyhow::Error>(move _1117)"] ∧
    instructions fn_prepare.toList 767 = [.assign "_1133" "move (_1116 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      .assign "_1115" "move _1133"] ∧
    instructions fn_prepare.toList 770 = [.assign "_1115.unclaimed_ir" "move _1134"] ∧
    instructions fn_prepare.toList 771 = [.assign "_1069" "move _1115"] ∧
    instructions fn_prepare.toList 775 = [.assign "_1136" "move _1064",
      .assign "_1137" "&mut _1069.cross_ref_indices",
      .assign "_1135" "(move _1136, move _1137)"] ∧
    instructions fn_prepare.toList 791 = [.mention "_ = _389.metadata"]) ∨
    (instructions fn_prepare.toList 755 = [.call "_1098" "bald_input_materialize::materialize_partial<'95257, '95258>(move _1099, move _1100, move _1103, move _1104, move _1105)"] ∧
    instructions fn_prepare.toList 764 = [.assign "_1123" "&(*_4)",
      .assign "_1124" "move _853",
      .assign "_1125" "&two-phase-mut (*_6)",
      .assign "_1126" "move _1094",
      .assign "_1127" "move _387",
      .assign "_1128" "move _388",
      .assign "_1129" "move _8",
      .call "_1116" "bald_elf_archive_prepare::prepare_loaded<'95543, '95544, '95545, '95546, '95547>(move _1117, move _1118, move _1121, move _1123, move _1124, move _1125, move _1126, move _1127, move _1128, move _1129)"] ∧
    instructions fn_prepare.toList 765 = [.call "_1115" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<bald_elf_driver_state::PreparedLink<'95555>, anyhow::Error>(move _1116)"] ∧
    instructions fn_prepare.toList 767 = [.assign "_1132" "move (_1115 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      .assign "_1114" "move _1132"] ∧
    instructions fn_prepare.toList 770 = [.assign "_1114.unclaimed_ir" "move _1133"] ∧
    instructions fn_prepare.toList 771 = [.assign "_1068" "move _1114"] ∧
    instructions fn_prepare.toList 775 = [.assign "_1135" "move _1063",
      .assign "_1136" "&mut _1068.cross_ref_indices",
      .assign "_1134" "(move _1135, move _1136)"] ∧
    instructions fn_prepare.toList 791 = [.mention "_ = _389.metadata"]) := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  first | exact .inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem recorded :
    (instructions fn_prepare.toList 813 = [.assign "_1158" "&(*_1159)",
      .assign "_1161" "&(*_5)",
      .assign "_1163" "&mut _1069",
      .assign "_1162" "&two-phase-mut (*_1163)",
      .assign "_1167" "&_76",
      .assign "_1166" "&(*_1167)",
      .call "_1165" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'95641, (alloc::vec::Vec<u8>, usize, bool), alloc::alloc::Global>(move _1166)"] ∧
    instructions fn_prepare.toList 815 = [.assign "_1168" "&(*_1169) with_metadata(read _1169.metadata)",
      .assign "_1172" "&(*_55) with_metadata(read _55.metadata)",
      .assign "_1174" "&_752",
      .assign "_1173" "&(*_1174)",
      .call "_1157" "bald_elf_prepare::early::record<'95715, '95716, '95717, '95718, '95719, '95720, '95721, '95722, '95723, '95724>(move _1158, move _1161, move _1162, move _1164, move _1168, move _1172, move _1173)"] ∧
    instructions fn_prepare.toList 816 = [.assign "_1176" "&(*_1)",
      .assign "_1177" "&(*_2)",
      .assign "_1178" "&(*_5)",
      .assign "_1180" "move _251",
      .assign "_1181" "move _721",
      .assign "_1182" "move _981",
      .assign "_1183" "move _1017",
      .assign "_1184" "move _134",
      .assign "_1179" "bald_elf_driver_state::PreparedLink { lld_symbol_names: move _1184, lld_member_names: move _1069.lld_member_names, lto_undefined: move _1069.lto_undefined, lto_ir: move _1069.lto_ir, lto_definitions: move _1181, lazy_definitions: move _1182, lazy_default_versions: move _1183, script_provided: move _1069.script_provided, early_defined: move _1069.early_defined, undefined: move _1069.undefined, archive_counts: move _1069.archive_counts, archive_members: move _1069.archive_members, unclaimed_ir: move _1069.unclaimed_ir, files: move _1069.files, debug_inputs: copy _1069.debug_inputs, file_indices: move _1069.file_indices, dsos: move _1069.dsos, dso_indices: move _1069.dso_indices, load_order: move _1069.load_order, cross_ref_indices: move _1069.cross_ref_indices, needed: move _1180, merge_pipeline: move _1069.merge_pipeline, gc_pipeline: move _1069.gc_pipeline, lto: move _1069.lto, excluded_lto_symbols: move _1069.excluded_lto_symbols, layout_prepopulate: move _1069.layout_prepopulate, write_workers: copy _1069.write_workers, lazy_target: copy _1069.lazy_target }"] ∧
    instructions fn_prepare.toList 821 = [.call "_1175" "bald_elf_prepare::secure_gateway_veneers<'95891, '95892, '95893, '95894, '95895, '95896>(move _1176, move _1177, move _1178, move _1179)"] ∧
    instructions fn_prepare.toList 822 = [.assign "_1186" "&(*_5)",
      .assign "_1185" "bald_elf_prepare::prepare_link_expanded::{closure#45} { _0: move _1186 }",
      .call "_0" "core::result::{core::result::Result<T, E>}::and_then<bald_elf_driver_state::PreparedLink<'96013>, anyhow::Error, bald_elf_driver_state::PreparedLink<'96014>, bald_elf_prepare::prepare_link_expanded::{closure#45}<'96015, '96016, '96017, '96018, '96019, '96020, '96021, '96022, '96023, '96024, '96013, '96014, '96027, '96028, '96029>>[bald_elf_prepare::prepare_link_expanded::{impl core::ops::function::FnOnce<(bald_elf_driver_state::PreparedLink<'_10>,), core::result::Result<bald_elf_driver_state::PreparedLink<'_11>, anyhow::Error>> for bald_elf_prepare::prepare_link_expanded::{closure#45}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14>}<'96015, '96016, '96017, '96018, '96019, '96020, '96021, '96022, '96023, '96024, '96013, '96014, '96027, '96028, '96029>, {built_in impl core::marker::Destruct for bald_elf_prepare::prepare_link_expanded::{closure#45}<'96015, '96016, '96017, '96018, '96019, '96020, '96021, '96022, '96023, '96024, '96013, '96014, '96027, '96028, '96029>}](move _1175, move _1185)"]) ∨
    (instructions fn_prepare.toList 813 = [.assign "_1157" "&(*_1158)",
      .assign "_1160" "&(*_5)",
      .assign "_1162" "&mut _1068",
      .assign "_1161" "&two-phase-mut (*_1162)",
      .assign "_1166" "&_76",
      .assign "_1165" "&(*_1166)",
      .call "_1164" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'95641, (alloc::vec::Vec<u8>, usize, bool), alloc::alloc::Global>(move _1165)"] ∧
    instructions fn_prepare.toList 815 = [.assign "_1167" "&(*_1168) with_metadata(read _1168.metadata)",
      .assign "_1171" "&(*_55) with_metadata(read _55.metadata)",
      .assign "_1173" "&_752",
      .assign "_1172" "&(*_1173)",
      .call "_1156" "bald_elf_prepare::early::record<'95715, '95716, '95717, '95718, '95719, '95720, '95721, '95722, '95723, '95724>(move _1157, move _1160, move _1161, move _1163, move _1167, move _1171, move _1172)"] ∧
    instructions fn_prepare.toList 816 = [.assign "_1175" "&(*_1)",
      .assign "_1176" "&(*_2)",
      .assign "_1177" "&(*_5)",
      .assign "_1179" "move _251",
      .assign "_1180" "move _721",
      .assign "_1181" "move _981",
      .assign "_1182" "move _1017",
      .assign "_1183" "move _134",
      .assign "_1178" "bald_elf_driver_state::PreparedLink { lld_symbol_names: move _1183, lld_member_names: move _1068.lld_member_names, lto_undefined: move _1068.lto_undefined, lto_ir: move _1068.lto_ir, lto_definitions: move _1180, lazy_definitions: move _1181, lazy_default_versions: move _1182, script_provided: move _1068.script_provided, early_defined: move _1068.early_defined, undefined: move _1068.undefined, archive_counts: move _1068.archive_counts, archive_members: move _1068.archive_members, unclaimed_ir: move _1068.unclaimed_ir, files: move _1068.files, debug_inputs: copy _1068.debug_inputs, file_indices: move _1068.file_indices, dsos: move _1068.dsos, dso_indices: move _1068.dso_indices, load_order: move _1068.load_order, cross_ref_indices: move _1068.cross_ref_indices, needed: move _1179, merge_pipeline: move _1068.merge_pipeline, gc_pipeline: move _1068.gc_pipeline, lto: move _1068.lto, excluded_lto_symbols: move _1068.excluded_lto_symbols, layout_prepopulate: move _1068.layout_prepopulate, write_workers: copy _1068.write_workers, lazy_target: copy _1068.lazy_target }"] ∧
    instructions fn_prepare.toList 821 = [.call "_1174" "bald_elf_prepare::secure_gateway_veneers<'95891, '95892, '95893, '95894, '95895, '95896>(move _1175, move _1176, move _1177, move _1178)"] ∧
    instructions fn_prepare.toList 822 = [.assign "_1185" "&(*_5)",
      .assign "_1184" "bald_elf_prepare::prepare_link_expanded::{closure#45} { _0: move _1185 }",
      .call "_0" "core::result::{core::result::Result<T, E>}::and_then<bald_elf_driver_state::PreparedLink<'96013>, anyhow::Error, bald_elf_driver_state::PreparedLink<'96014>, bald_elf_prepare::prepare_link_expanded::{closure#45}<'96015, '96016, '96017, '96018, '96019, '96020, '96021, '96022, '96023, '96024, '96013, '96014, '96027, '96028, '96029>>[bald_elf_prepare::prepare_link_expanded::{impl core::ops::function::FnOnce<(bald_elf_driver_state::PreparedLink<'_10>,), core::result::Result<bald_elf_driver_state::PreparedLink<'_11>, anyhow::Error>> for bald_elf_prepare::prepare_link_expanded::{closure#45}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14>}<'96015, '96016, '96017, '96018, '96019, '96020, '96021, '96022, '96023, '96024, '96013, '96014, '96027, '96028, '96029>, {built_in impl core::marker::Destruct for bald_elf_prepare::prepare_link_expanded::{closure#45}<'96015, '96016, '96017, '96018, '96019, '96020, '96021, '96022, '96023, '96024, '96013, '96014, '96027, '96028, '96029>}](move _1174, move _1184)"]) := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  first | exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The only replacement sits behind metadata Some. The mutable
metadata iterator is behind captured original positions Some. -/
theorem branches :
    (fn_prepare.toList[566]?.join.map Block.exit) = some
      (.switch (.variant "_344") [("core::option::Option::Some",567)] (some 614)) ∧
    (fn_prepare.toList[791]?.join.map Block.exit) = some
      (.switch (.variant "_389.metadata") [("core::option::Option::Some",792)] (some 812)) ∧
    ((instructions fn_prepare.toList 800).head? = some (.assign "_1069.lto_undefined" "move _1156") ∨
      (instructions fn_prepare.toList 800).head? = some (.assign "_1068.lto_undefined" "move _1155")) ∧
    (fn_prepare.toList[1042]?.join.map Block.exit) = some (.jump 112) ∧
    (fn_prepare.toList[938]?.join.map Block.exit) = some (.jump 716) := by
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
