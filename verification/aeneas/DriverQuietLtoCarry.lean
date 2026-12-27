import DriverResolutionStateControl
import Control_bald_elf_archive_prepare
import Control_bald_elf_prepare
import Control_bald_elf_provide_facts
import Control_bald_elf_driver
import Control_bald_elf_driver_state
import Control_bald_elf_lto_diagnostics

/-! Normal edges carrying PreparedLink. Fresh static GNU executable,
direct native objects, no script definitions or CLI script order, no
veneers, x86-64, no prepopulation or execute-only segment. The two
recorders and cross_refs receive the whole link by mutable reference. -/
namespace bald_undefined_diagnose.DriverQuietLto
open Aeneas.Control DriverResolutionState
open Control_bald_elf_archive_prepare Control_bald_elf_prepare Control_bald_elf_provide_facts Control_bald_elf_driver Control_bald_elf_driver_state Control_bald_elf_lto_diagnostics
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def entryPCs : List Nat :=
  [0,1,2,3] ++
    List.range' 9 11 ++
    [21,22,26,27,28,29,31,32,33,34] ++
    List.range' 36 5 ++
    List.range' 44 7 ++
    List.range' 57 13 ++
    List.range' 71 5 ++
    [80,81,82,83] ++
    List.range' 85 12 ++
    List.range' 102 6

def entryPick : Test → Option Choice
  | .value "move _11" | .value "move _12" | .value "move _41"
  | .value "move _45" | .value "move _58" | .value "move _66"
  | .value "move _124" | .value "move _135" | .value "move _146"
  | .value "move _192" => some (.arm "false")
  | .variant "_29" | .variant "_179" | .variant "_204" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | .variant "(*(*_5).elf).output_kind" => some (.arm "bald_args_elf::OutputKind::Executable")
  | .variant "_85" => some .other
  | _ => none

theorem entry : walk fn_prepare.toList entryPick 107 77 0 = some entryPCs := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  rfl

theorem captureSource :
    (instructions fn_prepare.toList 11 = [.assign "_20" "&(*_21) with_metadata(read _21.metadata)",
      .assign "_25" "&(*(*_5).elf).linking.no_cross_refs_from",
      .call "_24" "core::option::{core::option::Option<T>}::is_some<'7318, usize>(move _25)"] ∧
    instructions fn_prepare.toList 12 = [.call "_19" "bald_elf_prepare::positions::capture<'7527, '7528>(move _20, move _24)"] ∧
    instructions fn_prepare.toList 718 = [.assign "_1066" "&_19",
      .call "_1065" "core::option::{core::option::Option<T>}::as_deref<'94073, alloc::vec::Vec<(u8, usize, u32, usize)>, [(u8, usize, u32, usize)]>[alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}<(u8, usize, u32, usize), alloc::alloc::Global>](move _1066)"]) ∨
    (instructions fn_prepare.toList 11 = [.assign "_20" "&(*_21) with_metadata(read _21.metadata)",
      .assign "_25" "&(*(*_5).elf).linking.no_cross_refs_from",
      .call "_24" "core::option::{core::option::Option<T>}::is_some<'7318, usize>(move _25)"] ∧
    instructions fn_prepare.toList 12 = [.call "_19" "bald_elf_prepare::positions::capture<'7527, '7528>(move _20, move _24)"] ∧
    instructions fn_prepare.toList 718 = [.assign "_1065" "&_19",
      .call "_1064" "core::option::{core::option::Option<T>}::as_deref<'94073, alloc::vec::Vec<(u8, usize, u32, usize)>, [(u8, usize, u32, usize)]>[alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}<(u8, usize, u32, usize), alloc::alloc::Global>](move _1065)"]) := by
  simp only [fn_prepare,Array.toList_append,List.append_assoc]
  first | exact .inl ⟨rfl,rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl⟩

def constructedPCs : List Nat :=
  [481] ++
    List.range' 489 68 ++
    [833]

def constructedPick : Test → Option Choice
  | .value "move _798" | .value "move _791" => some (.arm "false")
  | _ => none

theorem constructed : walk fn_population.toList constructedPick 833 70 481 = some constructedPCs := by
  simp only [fn_population,Array.toList_append,List.append_assoc]
  rfl

def forwardedPCs : List Nat :=
  List.range' 0 7

theorem forwarded : walk fn_loaded.toList (fun _ => none) 6 7 0 = some forwardedPCs := by
  simp only [fn_loaded,Array.toList_append]
  rfl

theorem populationCall :
    instructions fn_loaded.toList 0 = [.assign "_11" "&(*_1)",
      .assign "_12" "&(*_2)",
      .assign "_13" "copy _3",
      .assign "_14" "&(*_4)",
      .assign "_15" "move _5",
      .assign "_16" "&two-phase-mut (*_6)",
      .assign "_17" "move _7",
      .assign "_18" "move _8",
      .assign "_19" "move _9",
      .assign "_20" "move _10",
      .call "_0" "bald_elf_archive_prepare::prepare_population<'231, '463, '464, '465, '466, bald_input_types::LoadedFile<'231>, for<'link, '_1_1, '_2_1, '_3_1, '_4_1, '_5_1, '_6_1, '_7_1, '_8_1> bald_resolve_extract::select_live_pipelined_globs<'link, '_1_1, '_2_1, '_3_1, '_4_1, '_5_1, '_6_1, '_7_1, '_8_1>, for<'link, '_1_1, '_2_1, '_3_1> bald_input_materialize::materialize_pre_indexed<'link, '_1_1, '_2_1, '_3_1>>[bald_elf_archive_prepare::{impl bald_elf_archive_prepare::ArchiveUnit<'link> for bald_input_types::LoadedFile<'link>}<'231>, for<'a where '231: 'a> core::convert::{impl core::convert::Into<U> for T}<&'235 bald_input_types::LoadedFile<'231>, bald_resolve_extract_types::input_ref::InputRef<'235, '231>>[bald_resolve_extract_types::input_ref::{impl core::convert::From<&'a bald_input_types::LoadedFile<'link>> for bald_resolve_extract_types::input_ref::InputRef<'a, 'link>}<'235, '231>], for<'_0_1, '_1_1, '_2_1, '_3_1, '_4_1, '_5_1, '_6_1, '_7_1 where '_5_1: '_4_1> bald_resolve_extract::{impl core::ops::function::Fn<(&'_1 bald_par::Par, &'link bald_input_storage::LinkStorage, &'_2 [bald_input_types::LoadedFile<'link>], bald_resolve_extract_types::Roots<'_3>, core::option::Option<&'_4 bald_input_materialize::PreParsed<'link>>, core::option::Option<&'_5 (dyn for<'_0_2> core::ops::function::Fn<(&'_0_2 bald_par::Par, usize, &'link bald_input_types::ObjectFile<'link>), ()> + core::marker::Sync + '_6)>, core::option::Option<&'_7 mut alloc::vec::Vec<bald_resolve_extract_types::WhyExtract<'link>>>, core::option::Option<(&'_8 [alloc::string::String], usize)>), core::result::Result<bald_resolve_extract_types::Selection, anyhow::Error>> for for<'link, '_1_1, '_2_1, '_3_1, '_4_1, '_5_1, '_6_1, '_7_1, '_8_1> bald_resolve_extract::select_live_pipelined_globs<'link, '_1_1, '_2_1, '_3_1, '_4_1, '_5_1, '_6_1, '_7_1, '_8_1>}<'231, '248, '249, '250, '251, '252, '253, '254, '255>, {built_in impl core::marker::Sync for for<'link, '_1_2, '_2_2, '_3_2, '_4_2, '_5_2, '_6_2, '_7_2, '_8_2> bald_resolve_extract::select_live_pipelined_globs<'link, '_1_2, '_2_2, '_3_2, '_4_2, '_5_2, '_6_2, '_7_2, '_8_2>}, for<'_0_1, '_1_1, '_2_1> bald_input_materialize::{impl core::ops::function::FnOnce<(&'_1 bald_par::Par, &'link bald_input_storage::LinkStorage, alloc::vec::Vec<bald_input_types::LoadedFile<'link>>, &'_2 [bool], core::option::Option<&'_3 bald_input_materialize::PreParsed<'link>>), core::result::Result<bald_input_materialize::MaterializedInputs<'link>, anyhow::Error>> for for<'link, '_1_1, '_2_1, '_3_1> bald_input_materialize::materialize_pre_indexed<'link, '_1_1, '_2_1, '_3_1>}<'231, '272, '273, '274>](move _11, move _12, move _13, move _14, move _15, move _16, move _17, const bald_resolve_extract::select_live_pipelined_globs<'476, '477, '478, '479, '480, '481, '482, '483, '484>, const bald_input_materialize::materialize_pre_indexed<'489, '490, '491, '492>, move _18, move _19, move _20)"] := by
  simp only [fn_loaded,Array.toList_append]
  rfl

def earlyReturnPCs : List Nat :=
  List.range' 0 6 ++
    [25,26,27]

def earlyReturnPick : Test → Option Choice
  | .value "move _21" | .value "move _22" => some (.arm "false")
  | _ => none

theorem earlyReturn : walk fn_early.toList earlyReturnPick 27 9 0 = some earlyReturnPCs := by
  simp only [fn_early,Array.toList_append]
  rfl

theorem recorders :
    instructions fn_early.toList 0 = [.assign "_9" "&(*_2)",
      .assign "_10" "&two-phase-mut (*_3)",
      .assign "_11" "&(*_4) with_metadata(read _4.metadata)",
      .assign "_12" "&(*_6) with_metadata(read _6.metadata)",
      .assign "_13" "&(*_7)",
      .call "_8" "bald_elf_provide_facts::defined::record<'216, '217, '218, '219, '220, '221, '222, '223>(move _9, move _10, move _11, move _12, move _13)"] ∧
    instructions fn_early.toList 1 = [.assign "_15" "&(*_1)",
      .assign "_16" "&(*_2)",
      .assign "_17" "&two-phase-mut (*_3)",
      .assign "_18" "&(*_5) with_metadata(read _5.metadata)",
      .assign "_19" "&(*_4) with_metadata(read _4.metadata)",
      .assign "_20" "&(*_7)",
      .call "_14" "bald_elf_provide_facts::record<'254, '255, '256, '257, '258, '259, '260, '261, '262>(move _15, move _16, move _17, move _18, move _19, move _20)"] ∧
    instructions fn_early.toList 2 = [.assign "_21" "copy (*(*_2).elf).linking.ld_lld"] ∧
    instructions fn_early.toList 26 = [.assign "_0" "()"] := by
  simp only [fn_early,Array.toList_append]
  exact ⟨rfl,rfl,rfl,rfl⟩

def withoutSectionsPCs : List Nat :=
  [0,1,2,263,264]

def withoutSectionsPick : Test → Option Choice
  | .variant "_7" => some .other
  | _ => none

theorem withoutSections : walk fn_defined.toList withoutSectionsPick 264 5 0 = some withoutSectionsPCs := by
  simp only [fn_defined,Array.toList_append,List.append_assoc]
  rfl

theorem noSections :
    instructions fn_defined.toList 0 = [.assign "_9" "&(*(*_1).elf).script.script_sections",
      .call "_8" "core::option::{core::option::Option<T>}::as_deref<'1534, alloc::rcs::arc::Arc<bald_script_sections::Sections>, bald_script_sections::Sections>[alloc::rcs::arc::{impl core::ops::deref::Deref<T> for alloc::rcs::arc::Arc<T>}<bald_script_sections::Sections, alloc::alloc::Global>](move _9)"] ∧
    instructions fn_defined.toList 1 = [.assign "_11" "&(*(*_1).elf)",
      .assign "_10" "bald_elf_provide_facts::defined::record::{closure} { _0: move _11 }",
      .call "_7" "core::option::{core::option::Option<T>}::filter<&'1616 bald_script_sections::Sections, bald_elf_provide_facts::defined::record::{closure}<'1617, '1618, '1619, '1620, '1621, '1622, '1623, '1624, '1616, '1626>>[for<'_0_1> bald_elf_provide_facts::defined::record::{impl core::ops::function::FnOnce<(&'_10 &'_8 bald_script_sections::Sections,), bool> for bald_elf_provide_facts::defined::record::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}<'1617, '1618, '1619, '1620, '1621, '1622, '1623, '1624, '1616, '1626, '1637>, {built_in impl core::marker::Destruct for bald_elf_provide_facts::defined::record::{closure}<'1617, '1618, '1619, '1620, '1621, '1622, '1623, '1624, '1616, '1626>}, {built_in impl core::marker::Destruct for &'1616 bald_script_sections::Sections}](move _8, move _10)"] ∧
    instructions fn_defined.toList 263 = [.assign "_0" "()"] := by
  simp only [fn_defined,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl⟩

def withoutProvidesPCs : List Nat :=
  List.range' 0 6 ++
    [382]

def withoutProvidesPick : Test → Option Choice
  | .value "move _7" | .value "move _9" => some (.arm "true")
  | _ => none

theorem withoutProvides : walk fn_record.toList withoutProvidesPick 382 7 0 = some withoutProvidesPCs := by
  simp only [fn_record,Array.toList_append,List.append_assoc]
  rfl

theorem noProvides :
    instructions fn_record.toList 0 = [.assign "_8" "&(*_4) with_metadata(read _4.metadata)",
      .call "_7" "core::slice::{[T]}::is_empty<'3549, bald_input_script::PositionalProvide>(move _8)"] ∧
    instructions fn_record.toList 2 = [.assign "_11" "&(*(*_2).elf).script.cli_script_order",
      .call "_10" "core::option::{core::option::Option<T>}::as_ref<'3557, alloc::boxed::Box<bald_input_script::CliScriptOrder>>(move _11)"] ∧
    instructions fn_record.toList 3 = [.assign "_12" "bald_elf_provide_facts::record::{closure} {  }",
      .call "_9" "core::option::{core::option::Option<T>}::is_none_or<&'3632 alloc::boxed::Box<bald_input_script::CliScriptOrder>, bald_elf_provide_facts::record::{closure}<'3633, '3634, '3635, '3636, '3637, '3638, '3639, '3640, '3641, '3632>>[bald_elf_provide_facts::record::{impl core::ops::function::FnOnce<(&'_9 alloc::boxed::Box<bald_input_script::CliScriptOrder>,), bool> for bald_elf_provide_facts::record::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}<'3633, '3634, '3635, '3636, '3637, '3638, '3639, '3640, '3641, '3632>, {built_in impl core::marker::Destruct for bald_elf_provide_facts::record::{closure}<'3633, '3634, '3635, '3636, '3637, '3638, '3639, '3640, '3641, '3632>}](move _10, move _12)"] ∧
    instructions fn_record.toList 5 = [.assign "_0" "()"] := by
  simp only [fn_record,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl⟩

def noVeneersPCs : List Nat :=
  [0,1,3] ++
    List.range' 5 6 ++
    [28,29,30,31,36,37]

def noVeneersPick : Test → Option Choice
  | .value "move _5" | .value "move _7" | .value "move _9" => some (.arm "false")
  | .variant "_10" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | _ => none

theorem noVeneers : walk fn_gateway.toList noVeneersPick 37 15 0 = some noVeneersPCs := by
  simp only [fn_gateway,Array.toList_append,List.append_assoc]
  rfl

theorem appendFiles :
    instructions fn_gateway.toList 6 = [.assign "_13" "&(*_14)",
      .assign "_17" "&(*(*_3).elf).linking.in_implib",
      .call "_16" "core::option::{core::option::Option<T>}::as_deref<'116, std::path::PathBuf, std::path::Path>[std::path::{impl core::ops::deref::Deref<std::path::Path> for std::path::PathBuf}](move _17)"] ∧
    instructions fn_gateway.toList 7 = [.assign "_19" "&mut _4.files",
      .assign "_18" "&two-phase-mut (*_19)",
      .call "_11" "bald_arm_cmse::append<'137, '138, '139, '140>(move _12, move _13, move _16, move _18)"] ∧
    instructions fn_gateway.toList 10 = [.assign "_22" "copy (_10 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      .assign "_9" "copy _22"] ∧
    instructions fn_gateway.toList 30 = [.assign "_23" "move _4",
      .assign "_0" "core::result::Result::Ok { _0: move _23 }"] := by
  simp only [fn_gateway,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl⟩

def closurePCs : List Nat :=
  [0,1,2]

theorem closure : walk fn_resumeCall.toList (fun _ => none) 2 3 0 = some closurePCs := by
  simp only [fn_resumeCall]
  rfl

theorem dispatch :
    instructions fn_resumeCall.toList 0 = [.assign "_3" "noretag move _2.0",
      .assign "_4" "move _3",
      .assign "_5" "&(*_1._0)",
      .call "_0" "bald_elf_prepare::resume_output_preparation<'45, '46, '47, '48>(move _4, move _5)"] := by
  simp only [fn_resumeCall]
  rfl

def nativeFilesPCs : List Nat :=
  List.range' 0 5 ++
    [23,24,25,26]

def nativeFilesPick : Test → Option Choice
  | .value "move _3" => some (.arm "false")
  | _ => none

theorem nativeFiles : walk fn_resume.toList nativeFilesPick 26 9 0 = some nativeFilesPCs := by
  simp only [fn_resume,Array.toList_append,List.append_assoc]
  rfl

def fileStepPCs : List Nat :=
  [26,27,34,51]

def fileStepPick : Test → Option Choice
  | .variant "_25" => some (.arm "core::option::Option::Some")
  | .value "move _29" => some (.arm "false")
  | _ => none

theorem fileStep : walk fn_resume.toList fileStepPick 51 4 26 = some fileStepPCs := by
  simp only [fn_resume,Array.toList_append,List.append_assoc]
  rfl

def exhaustedPCs : List Nat :=
  [26,27,28,31,32,33,49]

def exhaustedPick : Test → Option Choice
  | .variant "_25" => some (.arm "core::option::Option::None")
  | .variant "(*_39)" => some .other
  | _ => none

theorem exhausted : walk fn_resume.toList exhaustedPick 49 7 26 = some exhaustedPCs := by
  simp only [fn_resume,Array.toList_append,List.append_assoc]
  rfl

theorem returned :
    instructions fn_resume.toList 0 = [.assign "_9" "&_1.files",
      .call "_8" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'158, &'152 bald_input_types::ObjectFile<'153>, alloc::alloc::Global>(move _9)"] ∧
    instructions fn_resume.toList 26 = [.assign "_27" "&mut _24",
      .assign "_26" "&two-phase-mut (*_27)",
      .call "_25" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next<'518, '526, &'519 bald_input_types::ObjectFile<'520>>(move _26)"] ∧
    instructions fn_resume.toList 28 = [.assign "_39" "&_1.layout_prepopulate"] ∧
    instructions fn_resume.toList 32 = [.assign "_43" "move _1",
      .assign "_0" "core::result::Result::Ok { _0: move _43 }"] ∧
    instructions fn_resume.toList 34 = [.assign "_28" "copy (_25 as variant core::option::Option::Some)._0",
      .assign "_29" "copy (*(*_2).elf).layout.xosegment"] := by
  simp only [fn_resume,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def driverPCs : List Nat :=
  List.range' 0 6

def driverPick : Test → Option Choice
  | .variant "_5" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | _ => none

theorem driver : walk fn_expandedRun.toList driverPick 5 6 0 = some driverPCs := by
  simp only [fn_expandedRun,Array.toList_append,List.append_assoc]
  rfl

theorem handoff :
    instructions fn_expandedRun.toList 0 = [.assign "_3" "noretag move _2.0",
      .assign "_7" "&(*_3)",
      .assign "_8" "&(*_1._0)",
      .assign "_9" "&(*_1._1)",
      .assign "_10" "&(*_1._2)",
      .assign "_11" "&(*_1._3)",
      .assign "_12" "&two-phase-mut (*_1._4)",
      .assign "_13" "move _1._5",
      .assign "_14" "move _1._6",
      .call "_6" "bald_elf_prepare::prepare_link_expanded<'197, '198, '199, '200, '201, '202, '203, '204, '205, '206>(move _7, move _8, move _9, move _10, move _11, move _12, move _13, move _14)"] ∧
    instructions fn_expandedRun.toList 1 = [.call "_5" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<bald_elf_driver_state::PreparedLink<'209>, anyhow::Error>(move _6)"] ∧
    instructions fn_expandedRun.toList 3 = [.assign "_17" "move (_5 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      .assign "_4" "move _17"] ∧
    instructions fn_expandedRun.toList 5 = [.assign "_18" "&(*_1._7) with_metadata(read _1._7.metadata)",
      .assign "_4.debug_inputs" "move _18",
      .assign "_19" "copy (*_1._8)",
      .assign "_4.write_workers" "move _19",
      .assign "_21" "&(*_3)",
      .assign "_22" "&(*_1._0)",
      .assign "_23" "&(*_1._1)",
      .assign "_24" "&(*_1._2)",
      .assign "_25" "&(*_1._3)",
      .assign "_26" "&two-phase-mut (*_1._4)",
      .assign "_27" "copy (*_1._9).execution.layout_tuning",
      .assign "_28" "move _4",
      .call "_20" "bald_elf_finish::finish_link_expanded<'356, '357, '358, '359, '360, '361, '362, '363, '364>(move _21, move _22, move _23, move _24, move _25, move _26, move _27, move _28)"] := by
  simp only [fn_expandedRun,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl⟩

def indicesPCs : List Nat :=
  [0,1,2]

theorem indices : walk fn_cross.toList (fun _ => none) 2 3 0 = some indicesPCs := by
  simp only [fn_cross]
  rfl

theorem indicesOnly :
    instructions fn_cross.toList 0 = [.assign "_4" "&two-phase-mut (*_1).cross_ref_indices",
      .call "_3" "core::option::{core::option::Option<T>}::take<'23, alloc::vec::Vec<usize>>(move _4)"] ∧
    instructions fn_cross.toList 1 = [.assign "_6" "&_2",
      .assign "_7" "&(*_1).file_indices",
      .assign "_5" "bald_elf_driver_state::{bald_elf_driver_state::PreparedLink<'link>}::cross_refs::{closure} { _0: move _6, _1: move _7 }",
      .call "_0" "core::option::{core::option::Option<T>}::or_else<alloc::vec::Vec<usize>, bald_elf_driver_state::{bald_elf_driver_state::PreparedLink<'link>}::cross_refs::{closure}<'53, '54, '55, '56>>[bald_elf_driver_state::{bald_elf_driver_state::PreparedLink<'link>}::cross_refs::{impl core::ops::function::FnOnce<(), core::option::Option<alloc::vec::Vec<usize>>> for bald_elf_driver_state::{bald_elf_driver_state::PreparedLink<'link>}::cross_refs::{closure}<'link, '_1, '_2, '_3>}<'53, '54, '55, '56>, {built_in impl core::marker::Destruct for bald_elf_driver_state::{bald_elf_driver_state::PreparedLink<'link>}::cross_refs::{closure}<'53, '54, '55, '56>}, alloc::vec::Vec::{impl core::marker::Destruct for alloc::vec::Vec<T>}<usize, alloc::alloc::Global>](move _3, move _5)"] := by
  simp only [fn_cross]
  exact ⟨rfl,rfl⟩

def quietPCs : List Nat :=
  [0,1,2,12,164]

def quietPick : Test → Option Choice
  | .value "move _7" => some (.arm "true")
  | _ => none

theorem quiet : walk fn_check.toList quietPick 164 5 0 = some quietPCs := by
  simp only [fn_check,Array.toList_append,List.append_assoc]
  rfl

def nonemptyPCs : List Nat :=
  [0,1,3]

def nonemptyPick : Test → Option Choice
  | .value "move _7" => some (.arm "false")
  | _ => none

theorem nonempty : walk fn_check.toList nonemptyPick 3 3 0 = some nonemptyPCs := by
  simp only [fn_check,Array.toList_append,List.append_assoc]
  rfl

theorem firstReturn :
    instructions fn_check.toList 0 = [.assign "_8" "&(*_4) with_metadata(read _4.metadata)",
      .call "_7" "core::slice::{[T]}::is_empty<'950, bald_script_name::Name>(move _8)"] ∧
    instructions fn_check.toList 12 = [.assign "_15" "()",
      .assign "_0" "core::result::Result::Ok { _0: move _15 }"] := by
  simp only [fn_check,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl⟩

#print axioms entry
#print axioms captureSource
#print axioms constructed
#print axioms forwarded
#print axioms populationCall
#print axioms earlyReturn
#print axioms recorders
#print axioms withoutSections
#print axioms noSections
#print axioms withoutProvides
#print axioms noProvides
#print axioms noVeneers
#print axioms appendFiles
#print axioms closure
#print axioms dispatch
#print axioms nativeFiles
#print axioms fileStep
#print axioms exhausted
#print axioms returned
#print axioms driver
#print axioms handoff
#print axioms indices
#print axioms indicesOnly
#print axioms quiet
#print axioms nonempty
#print axioms firstReturn
end bald_undefined_diagnose.DriverQuietLto
