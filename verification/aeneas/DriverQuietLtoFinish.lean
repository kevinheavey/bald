import DriverResolutionStateControl
import Control_bald_elf_finish
import Control_bald_elf_archive_prepare

/-! Trace from the archive constructor and from entry to finish_link_expanded.
The same edges run in both builds. Rustc numbers the constructor and
post-overflow-check locals differently. Keep both sets of operands exact. -/
namespace bald_undefined_diagnose.DriverQuietLto
open Aeneas.Control DriverResolutionState
open Control_bald_elf_finish Control_bald_elf_archive_prepare
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def toOutputPCs : List Nat :=
  List.range' 0 6 ++
    List.range' 15 55 ++
    List.range' 91 9 ++
    [101,102,138]

def toOutputPick : Test → Option Choice
  | .variant "(*_48)" => some (.arm "core::option::Option::None")
  | .value "move _92" | .value "move _196" | .value "move _220"
  | .value "move _221" | .value "move _223" => some (.arm "false")
  | .variant "_93" | .variant "_104" | .variant "_139"
  | .variant "_165" | .variant "_175" | .variant "_184" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | .value "move _218" => some (.arm "true")
  | _ => none

theorem toOutput : walk fn_finish.toList toOutputPick 138 73 0 = some toOutputPCs := by
  simp only [fn_finish,Array.toList_append,List.append_assoc]
  rfl


def toMergePCs : List Nat :=
  [138] ++
    List.range' 140 6 ++
    [147,148,149] ++
    List.range' 152 17 ++
    List.range' 178 14 ++
    List.range' 194 11 ++
    List.range' 212 18 ++
    [233,235,236,237,238] ++
    List.range' 240 5 ++
    [254,255,256,257]

def toMergePick : Test → Option Choice
  | .value "move _262" | .value "move _264" | .value "move _312"
  | .value "move _411" | .value "move _414" => some (.arm "true")
  | .value "move _265" | .value "move _355" | .value "move _382"
  | .value "move _383" | .value "move _418" | .value "move _419"
  | .value "move _420" | .value "move _423" | .value "move _429" => some (.arm "false")
  | .variant "_303" | .variant "_342" | .variant "_348" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | .variant "(*_436.0)" => some .other
  | _ => none


def toMergeAltPick : Test → Option Choice
  | .value "move _261" | .value "move _263" | .value "move _311"
  | .value "move _410" | .value "move _413" => some (.arm "true")
  | .value "move _264" | .value "move _354" | .value "move _381"
  | .value "move _382" | .value "move _417" | .value "move _418"
  | .value "move _419" | .value "move _422" | .value "move _428" => some (.arm "false")
  | .variant "_302" | .variant "_341" | .variant "_347" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | .variant "(*_435.0)" => some .other
  | _ => none


theorem toMerge : walk fn_finish.toList toMergePick 257 84 138 = some toMergePCs ∨
    walk fn_finish.toList toMergeAltPick 257 84 138 = some toMergePCs := by
  simp only [fn_finish,Array.toList_append,List.append_assoc]
  first | exact .inl rfl | exact .inr rfl

def toRequestPCs : List Nat :=
  [257] ++
    List.range' 278 15 ++
    List.range' 295 10 ++
    List.range' 308 20 ++
    List.range' 329 5 ++
    List.range' 335 5 ++
    List.range' 342 14 ++
    [357,358] ++
    List.range' 361 6 ++
    List.range' 369 5 ++
    List.range' 379 5 ++
    [385,386,387,390,391,392,393,395] ++
    List.range' 400 5 ++
    [406,407,408,409] ++
    List.range' 411 5 ++
    List.range' 417 18

def toRequestPick : Test → Option Choice
  | .variant "_470" => some .other
  | .variant "_504" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | .value "move _541" | .value "move _560" | .value "move _561"
  | .value "move _629" | .value "move _636" | .value "move _642"
  | .value "move _694" | .value "move _696" | .value "move _703"
  | .value "move _704" | .value "move _713" | .value "move _723"
  | .value "move _725" | .value "move _734" | .value "move _736"
  | .value "move _746" | .value "move _762" | .value "move _769" => some (.arm "false")
  | _ => none


def toRequestAltPick : Test → Option Choice
  | .variant "_469" => some .other
  | .variant "_503" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | .value "move _540" | .value "move _559" | .value "move _560"
  | .value "move _628" | .value "move _635" | .value "move _641"
  | .value "move _693" | .value "move _695" | .value "move _702"
  | .value "move _703" | .value "move _712" | .value "move _722"
  | .value "move _724" | .value "move _733" | .value "move _735"
  | .value "move _745" | .value "move _761" | .value "move _768" => some (.arm "false")
  | _ => none


theorem toRequest : walk fn_finish.toList toRequestPick 434 128 257 = some toRequestPCs ∨
    walk fn_finish.toList toRequestAltPick 434 128 257 = some toRequestPCs := by
  simp only [fn_finish,Array.toList_append,List.append_assoc]
  first | exact .inl rfl | exact .inr rfl

theorem moved :
    instructions fn_finish.toList 0 = [.assign "_10" "&two-phase-mut _8",
      .assign "_11" "copy (*(*_5).elf).linking.no_cross_refs_from",
      .call "_9" "bald_elf_driver_state::{bald_elf_driver_state::PreparedLink<'link>}::cross_refs<'4598, '4602>(move _10, move _11)"] ∧
    (instructions fn_finish.toList 1).take 3 = [.assign "_12" "move _8.lld_symbol_names",
      .assign "_13" "move _8.lld_member_names",
      .assign "_14" "move _8.lto_undefined"] := by
  simp only [fn_finish,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl⟩

theorem created :
    (instructions fn_population.toList 491 = [.call "_812" "alloc::vec::{alloc::vec::Vec<T>}::new<bald_script_name::Name>()"] ∧
    (instructions fn_population.toList 496).drop 5 = [.assign "_796" "bald_elf_driver_state::PreparedLink { lld_symbol_names: move _811, lld_member_names: move _797, lto_undefined: move _812, lto_ir: move _813, lto_definitions: move _814, lazy_definitions: move _815, lazy_default_versions: move _816, script_provided: move _817, early_defined: move _818, undefined: move _825, archive_counts: move _826, archive_members: move _819, unclaimed_ir: move _820, files: move _828, debug_inputs: move _822, file_indices: move _829, dsos: move _830, dso_indices: move _831, load_order: move _832, cross_ref_indices: move _833, needed: move _834, merge_pipeline: move _835, gc_pipeline: move _836, lto: move _837, excluded_lto_symbols: move _827, layout_prepopulate: move _838, write_workers: move _821, lazy_target: move _839 }"] ∧
    instructions fn_population.toList 521 = [.assign "_0" "core::result::Result::Ok { _0: move _796 }"]) ∨
    (instructions fn_population.toList 491 = [.call "_805" "alloc::vec::{alloc::vec::Vec<T>}::new<bald_script_name::Name>()"] ∧
    (instructions fn_population.toList 496).drop 5 = [.assign "_789" "bald_elf_driver_state::PreparedLink { lld_symbol_names: move _804, lld_member_names: move _790, lto_undefined: move _805, lto_ir: move _806, lto_definitions: move _807, lazy_definitions: move _808, lazy_default_versions: move _809, script_provided: move _810, early_defined: move _811, undefined: move _818, archive_counts: move _819, archive_members: move _812, unclaimed_ir: move _813, files: move _821, debug_inputs: move _815, file_indices: move _822, dsos: move _823, dso_indices: move _824, load_order: move _825, cross_ref_indices: move _826, needed: move _827, merge_pipeline: move _828, gc_pipeline: move _829, lto: move _830, excluded_lto_symbols: move _820, layout_prepopulate: move _831, write_workers: move _814, lazy_target: move _832 }"] ∧
    instructions fn_population.toList 521 = [.assign "_0" "core::result::Result::Ok { _0: move _789 }"]) := by
  simp only [fn_population,Array.toList_append,List.append_assoc]
  first | exact .inl ⟨rfl,rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl⟩

theorem request :
    ((instructions fn_finish.toList 350).drop 1 = [.assign "_674" "&_14",
      .assign "_673" "&(*_674)",
      .call "_672" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'10342, bald_script_name::Name, alloc::alloc::Global>(move _673)"] ∧
    (instructions fn_finish.toList 351).take 1 = [.assign "_671" "&(*_672) with_metadata(read _672.metadata)"] ∧
    (instructions fn_finish.toList 431).take 3 = [.assign "_811" "&(*_812) with_metadata(read _812.metadata)",
      .assign "_815" "move _339",
      .assign "_610" "bald_elf_finish_resolution::resolution::ResolutionRequest { resolve: move _611, lto_undefined: move _671, archive_visibility: move _675, ignore_unresolved: move _677, require_defined: move _681, warn_common: move _683, just_symbol_files: move _684, layout_control: move _688, synthetic: move _690, gc: move _707, pre_layout: move _755, timer: move _778, files: move _779, dsos: move _783, undefined: move _787, force_undefined: move _791, ranks: move _799, merge_pipeline: move _800, bin_options: move _806, phase1: move _809, orphans: move _811, discarded: move _810, gc_work: move _815 }"] ∧
    instructions fn_finish.toList 434 = [.call "_606" "bald_elf_finish_resolution::resolution::run<'11009, '11010, '11011, '11012, '11013>(move _607, move _608, move _609, move _610)"]) ∨
    ((instructions fn_finish.toList 350).drop 1 = [.assign "_673" "&_14",
      .assign "_672" "&(*_673)",
      .call "_671" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'10342, bald_script_name::Name, alloc::alloc::Global>(move _672)"] ∧
    (instructions fn_finish.toList 351).take 1 = [.assign "_670" "&(*_671) with_metadata(read _671.metadata)"] ∧
    (instructions fn_finish.toList 431).take 3 = [.assign "_810" "&(*_811) with_metadata(read _811.metadata)",
      .assign "_814" "move _338",
      .assign "_609" "bald_elf_finish_resolution::resolution::ResolutionRequest { resolve: move _610, lto_undefined: move _670, archive_visibility: move _674, ignore_unresolved: move _676, require_defined: move _680, warn_common: move _682, just_symbol_files: move _683, layout_control: move _687, synthetic: move _689, gc: move _706, pre_layout: move _754, timer: move _777, files: move _778, dsos: move _782, undefined: move _786, force_undefined: move _790, ranks: move _798, merge_pipeline: move _799, bin_options: move _805, phase1: move _808, orphans: move _810, discarded: move _809, gc_work: move _814 }"] ∧
    instructions fn_finish.toList 434 = [.call "_605" "bald_elf_finish_resolution::resolution::run<'11009, '11010, '11011, '11012, '11013>(move _606, move _607, move _608, move _609)"]) := by
  simp only [fn_finish,Array.toList_append,List.append_assoc]
  first | exact .inl ⟨rfl,rfl,rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl,rfl⟩

#print axioms toOutput
#print axioms toMerge
#print axioms toRequest
#print axioms moved
#print axioms created
#print axioms request
end bald_undefined_diagnose.DriverQuietLto
