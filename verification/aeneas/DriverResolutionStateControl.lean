import Control_bald_elf_finish_resolution

/-! Normal ULLBC edges from driver.manifest, resolution::run. The control
backend exposes operations as labels. The values below are the ordinary
input and library result discriminants, not a semantics of foreign code. -/
namespace bald_undefined_diagnose.DriverResolutionState
open Aeneas.Control Control_bald_elf_finish_resolution
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

inductive Site where
  | aliases | common | references | dynamic | lto | diagnose
  deriving DecidableEq, Repr

/-- Select by the operand actually switched on. None is the fallback of
a Some-only switch. No default decision for unrecognised tests. -/
def ordinary (allocate print : Bool) : Test → Option Choice
  | .value "move _33" | .value "move _144"
  | .value "move _614" => some (.arm "false") -- GNU
  | .value "move _68" | .value "move _124" => some (.arm "true") -- empty roots and provides
  | .value "move _76" | .value "move _100" | .value "move _396"
  | .value "move _463" | .value "move _468" => some (.arm "false") -- no GC
  | .value "move _145" | .value "move _146" | .value "move _582"
  | .value "move _586" | .value "move _661" => some (.arm "false") -- static executable
  | .variant "(*_79)" | .variant "_73" | .variant "_265" => some .other
  | .value "move _440" | .value "move _456" | .value "move _511" => some (.arm "false") -- _75
  | .value "move _462" => some (.arm (toString print))
  | .value "move _557" => some (.arm (toString allocate))
  | .variant "_243" => some (.arm "bald_elf_finish_resolution::resolution::ResolveArm::WithoutGc")
  | .variant "_244" | .variant "_250" | .variant "_291" | .variant "_558"
  | .variant "_573" | .variant "_599" | .variant "_628" =>
    some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | _ => none

/-- Stop immediately after calling diagnosis, before matching its result.
Exhaustion, abort, early return and absent arms cannot certify arrival. -/
def walk (p : List (Option Block)) (pick : Test → Option Choice) (stop : Nat) :
    Nat → Nat → Option (List Nat)
  | 0, _ => none
  | n+1, pc => do
    let some b ← p[pc]? | none
    if pc = stop then return [pc]
    let dst ← match b.exit with
      | .jump target => some target
      | .switch t _ _ => do b.exit.edges.lookup (← pick t)
      | _ => none
    return pc :: (← walk p pick stop n dst)

def ops (p : List (Option Block)) (pc : Nat) : List Op :=
  (p[pc]?.join.map Block.ops).getD []

def path (allocate print : Bool) := walk fn_run.toList (ordinary allocate print) 488 120 0

def pcs (allocate print : Bool) : List Nat :=
  [0,1,2,3,40,41,42,43,46,47,51,52,64,65,80,81,82,83,84,85,86,87,88,89,90,91,
   105,106,107,108,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,
   136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,222,223,328,329,330,
   331,358,359,360,361,362,363,370,373] ++ (if print then [374] else []) ++
   [376,377,378,418,436] ++ (if allocate then [437,438,439,440,441,442] else []) ++
   [455,457,458,460,461,462,463,464,465,466,467,468,469,470,471,472,477,478,479,
    480,481,482,483,484,485,487,488]

theorem reached (allocate print : Bool) : path allocate print = some (pcs allocate print) := by
  unfold path
  simp only [fn_run,Array.toList_append,List.append_assoc]
  cases allocate <;> cases print <;> rfl

/-- Destination locals of the call instructions pinned below. -/
def project : Op → Option Site
  | .call "_431" _ => some .aliases
  | .call "_559" _ => some .common
  | .call "_574" _ => some .references
  | .call "_600" _ => some .dynamic
  | .call "_629" _ => some .lto
  | .call "_666" _ => some .diagnose
  | _ => none

def route (allocate print : Bool) :=
  (path allocate print).map fun blocks => (blocks.flatMap (ops fn_run.toList)).filterMap project

theorem ordinary_route (allocate print : Bool) :
    route allocate print = some ([.aliases] ++ (if allocate then [.common] else []) ++
      [.references,.dynamic,.lto,.diagnose]) := by
  unfold route
  rw [reached]
  simp only [fn_run,Array.toList_append,List.append_assoc]
  cases allocate <;> cases print <;> rfl

#print axioms reached
#print axioms ordinary_route
/-- Pin the writes and calls along the trace, omitting destructor labels. -/
def instructions (p : List (Option Block)) (n : Nat) :=
  (ops p n).filter fun op => match op with | .drop _ => false | _ => true

/-- The worker actually constructs the variant selected at block 140. -/
theorem disabled :
    walk fn_resolve.toList (fun t => if t = .variant "_1._12" then
      some (.arm "bald_elf_finish_resolution::resolution::GcWork::Disabled") else none)
      115 8 17 = some [17,18,19,20,113,114,115] := rfl

theorem withoutGc :
    instructions fn_resolve.toList 18 = [.assign "_119" "move _4",
      .assign "_118" "bald_elf_finish_resolution::resolution::ResolveArm::WithoutGc { _0: move _119 }"] ∧
    instructions fn_resolve.toList 19 = [.assign "_0" "core::result::Result::Ok { _0: move _118 }"] := by
  simp only [fn_resolve,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl⟩

theorem guards :
    instructions fn_run.toList 3 = [.assign "_9" "copy _4.resolve",
      .assign "_10" "copy _4.lto_undefined",
      .assign "_11" "copy _4.archive_visibility",
      .assign "_12" "copy _4.ignore_unresolved",
      .assign "_13" "copy _4.require_defined",
      .assign "_14" "copy _4.warn_common",
      .assign "_15" "copy _4.just_symbol_files",
      .assign "_16" "copy _4.layout_control",
      .assign "_17" "copy _4.synthetic",
      .assign "_18" "copy _4.gc",
      .assign "_19" "copy _4.pre_layout",
      .assign "_20" "move _4.timer",
      .assign "_21" "copy _4.files",
      .assign "_22" "copy _4.dsos",
      .assign "_23" "copy _4.undefined",
      .assign "_24" "copy _4.force_undefined",
      .assign "_25" "copy _4.ranks",
      .assign "_26" "copy _4.merge_pipeline",
      .assign "_27" "copy _4.bin_options",
      .assign "_28" "move _4.phase1",
      .assign "_29" "copy _4.orphans",
      .assign "_30" "move _4.discarded",
      .assign "_31" "move _4.gc_work",
      .assign "_33" "copy _9.symbols.ld_lld"] ∧
    instructions fn_run.toList 40 = [.call "_32" "alloc::vec::{alloc::vec::Vec<T>}::new<bald_script_name::Name>()"] ∧
    instructions fn_run.toList 41 = [.assign "_69" "&_32",
      .call "_68" "alloc::vec::{alloc::vec::Vec<T>}::is_empty<'2677, bald_script_name::Name, alloc::alloc::Global>(move _69)"] ∧
    instructions fn_run.toList 46 = [.assign "_74" "&_9.script",
      .call "_73" "core::option::{core::option::Option<T>}::as_deref<'2750, bald_script_sections::Frozen<&'2735 bald_script_sections::Sections>, bald_script_sections::Sections>[bald_script_sections::{impl core::ops::deref::Deref<bald_script_sections::Sections> for bald_script_sections::Frozen<S>}<&'2735 bald_script_sections::Sections>[core::borrow::{impl core::borrow::Borrow<T> for &'_0 T}<'2735, bald_script_sections::Sections>]](move _74)"] ∧
    instructions fn_run.toList 47 = [.assign "_76" "copy _18.enabled"] ∧
    instructions fn_run.toList 51 = [.assign "_75" "const false"] ∧
    instructions fn_run.toList 52 = [.assign "_79" "&_9.script"] ∧
    instructions fn_run.toList 65 = [.assign "_100" "copy _18.enabled"] ∧
    instructions fn_run.toList 80 = [.assign "_99" "const false"] ∧
    instructions fn_run.toList 89 = [.assign "_125" "&_121.1",
      .call "_124" "alloc::vec::{alloc::vec::Vec<T>}::is_empty<'3963, (&'3957 [u8], alloc::vec::Vec<&'3958 [u8]>), alloc::alloc::Global>(move _125)"] ∧
    instructions fn_run.toList 105 = [.assign "_144" "copy _9.symbols.ld_lld"] ∧
    instructions fn_run.toList 106 = [.assign "_145" "copy _9.relocatable"] ∧
    instructions fn_run.toList 107 = [.assign "_147" "copy _17",
      .call "_146" "bald_layout_bin_names::{bald_layout_bin_names::SyntheticPolicy}::is_dynamic(move _147)"] := by
  simp only [fn_run,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem binder :
    instructions fn_run.toList 130 = [.assign "_202" "move _204.0",
      .assign "_203" "move _204.1"] ∧
    instructions fn_run.toList 131 = [.assign "_245" "move _202",
      .call "_244" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<bald_elf_finish_resolution::resolution::ResolveArm<'8455>, anyhow::Error>(move _245)"] ∧
    instructions fn_run.toList 133 = [.assign "_248" "move (_244 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      .assign "_243" "move _248"] ∧
    instructions fn_run.toList 140 = [.assign "_259" "core::option::Option::None {  }",
      .assign "_260" "core::option::Option::None {  }",
      .assign "_262" "copy _18.keep_exported",
      .assign "_263" "core::option::Option::None {  }",
      .assign "_261" "bald_elf_common_policy::gc_exports::Roots { keep_exported: move _262, dynamic_list: move _263 }"] ∧
    instructions fn_run.toList 141 = [.assign "_289" "move (_243 as variant bald_elf_finish_resolution::resolution::ResolveArm::WithoutGc)._0",
      .assign "_293" "&mut _174",
      .assign "_295" "&(*_1)",
      .assign "_296" "move _289",
      .assign "_294" "(move _295, move _296)",
      .call "_292" "bald_elf_finish_resolution::resolution::run::{impl core::ops::function::FnMut<(&'_39 bald_par::Par, bald_resolve_shards::ResolveMid<'_5>), core::result::Result<bald_resolve_types::Resolution<'_6>, anyhow::Error>> for bald_elf_finish_resolution::resolution::run::{closure#7}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14, '_15, '_16, '_17, '_18, '_19, '_20, '_21, '_22, '_23, '_24, '_25, '_26, '_27, '_28, '_29, '_30, '_31, '_32, '_33, '_34, '_35, '_36, '_37, '_38>}::call_mut<'8711, '8712, '8713, '8714, '8715, '8716, '8717, '8718, '8719, '8720, '8721, '8722, '8723, '8724, '8725, '8726, '8727, '8728, '8729, '8730, '8731, '8732, '8733, '8734, '8735, '8736, '8737, '8738, '8739, '8740, '8741, '8742, '8743, '8744, '8745, '8746, '8747, '8748, '8749, '8750, '8793>(move _293, move _294)"] ∧
    instructions fn_run.toList 143 = [.call "_291" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<bald_resolve_types::Resolution<'8922>, anyhow::Error>(move _292)"] ∧
    instructions fn_run.toList 145 = [.assign "_299" "move (_291 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      .assign "_290" "move _299"] ∧
    instructions fn_run.toList 146 = [.assign "_300" "core::option::Option::None {  }",
      .assign "_266" "(move _290, move _300)"] ∧
    instructions fn_run.toList 222 = [.assign "_264" "move _266.0",
      .assign "_265" "move _266.1"] := by
  simp only [fn_run,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem noMarking :
    instructions fn_run.toList 223 = [] ∧
    instructions fn_run.toList 328 = [.assign "_392" "&two-phase-mut (*_20)",
      .assign "_394" "&bald_elf_finish_resolution::resolution::run::{promoted_const} with_metadata(const 7usize)",
      .assign "_393" "&(*_394) with_metadata(read _394.metadata)",
      .call "_391" "bald_timing::{bald_timing::Timer}::phase<'9198, '9199>(move _392, move _393)"] ∧
    instructions fn_run.toList 329 = [.call "_395" "bald_memory_advice::metadata_resolved()"] ∧
    instructions fn_run.toList 330 = [] ∧
    instructions fn_run.toList 331 = [.assign "_396" "copy _18.enabled"] ∧
    instructions fn_run.toList 358 = [.assign "_429" "&_259",
      .call "_428" "core::option::{core::option::Option<T>}::as_deref<'9268, alloc::vec::Vec<bald_script_name::Name>, [bald_script_name::Name]>[alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}<bald_script_name::Name, alloc::alloc::Global>](move _429)"] ∧
    instructions fn_run.toList 359 = [.assign "_430" "&(*_23) with_metadata(read _23.metadata)",
      .call "_427" "core::option::{core::option::Option<T>}::unwrap_or<&'9289 [bald_script_name::Name]>[{built_in impl core::marker::Destruct for &'9289 [bald_script_name::Name]}](move _428, move _430)"] ∧
    instructions fn_run.toList 360 = [.assign "_433" "&mut _264",
      .assign "_432" "&two-phase-mut (*_433)",
      .assign "_434" "&(*_21) with_metadata(read _21.metadata)",
      .assign "_438" "&_30",
      .assign "_437" "&(*_438)",
      .call "_436" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'9328, core::option::Option<alloc::vec::Vec<bool>>, alloc::alloc::Global>(move _437)"] ∧
    instructions fn_run.toList 361 = [.assign "_435" "&(*_436) with_metadata(read _436.metadata)",
      .assign "_439" "copy _9.symbols.ld_lld",
      .call "_431" "bald_script_gc_roots::discarded_alias_values<'9390, '9391, '9392, '9393, '9394>(move _432, move _434, move _435, move _439)"] ∧
    instructions fn_run.toList 362 = [.assign "_440" "copy _75"] ∧
    instructions fn_run.toList 363 = [] ∧
    instructions fn_run.toList 370 = [.assign "_456" "copy _75"] := by
  simp only [fn_run,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem allocation :
    instructions fn_run.toList 373 = [.assign "_462" "copy _18.print_collected_sections"] ∧
    instructions fn_run.toList 374 = [.assign "_463" "copy _18.enabled"] ∧
    instructions fn_run.toList 376 = [.assign "_461" "const false"] ∧
    instructions fn_run.toList 377 = [.assign "_465" "&(*_1)",
      .assign "_466" "&(*_21) with_metadata(read _21.metadata)",
      .assign "_467" "&_264",
      .assign "_464" "bald_elf_finish_resolution::resolution::run::{closure#14} { _0: move _465, _1: move _466, _2: move _467 }",
      .call "_460" "core::bool::{bool}::then<std::collections::hash::map::HashMap<bald_input_types::GlobalId, bald_input_types::InputSymbolId, rustc_hash::FxBuildHasher, alloc::alloc::Global>, bald_elf_finish_resolution::resolution::run::{closure#14}<'9623, '9624, '9625, '9626, '9627, '9628, '9629, '9630, '9631, '9632, '9633>>[bald_elf_finish_resolution::resolution::run::{impl core::ops::function::FnOnce<(), std::collections::hash::map::HashMap<bald_input_types::GlobalId, bald_input_types::InputSymbolId, rustc_hash::FxBuildHasher, alloc::alloc::Global>> for bald_elf_finish_resolution::resolution::run::{closure#14}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10>}<'9623, '9624, '9625, '9626, '9627, '9628, '9629, '9630, '9631, '9632, '9633>, {built_in impl core::marker::Destruct for bald_elf_finish_resolution::resolution::run::{closure#14}<'9623, '9624, '9625, '9626, '9627, '9628, '9629, '9630, '9631, '9632, '9633>}](move _461, move _464)"] ∧
    instructions fn_run.toList 378 = [.assign "_468" "copy _18.enabled"] ∧
    instructions fn_run.toList 418 = [.assign "_511" "copy _75"] ∧
    instructions fn_run.toList 436 = [.assign "_557" "copy _9.allocate_common"] ∧
    instructions fn_run.toList 437 = [.assign "_560" "&(*_1)",
      .assign "_561" "&(*_3)",
      .assign "_562" "copy _73",
      .assign "_563" "&(*_21) with_metadata(read _21.metadata)",
      .assign "_567" "&_30",
      .assign "_566" "&(*_567)",
      .call "_565" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'9990, core::option::Option<alloc::vec::Vec<bool>>, alloc::alloc::Global>(move _566)"] ∧
    instructions fn_run.toList 438 = [.assign "_564" "&(*_565) with_metadata(read _565.metadata)",
      .assign "_569" "&mut _264",
      .assign "_568" "&two-phase-mut (*_569)",
      .call "_559" "bald_elf_section_edits::discard_common<'10045, '10046, '10047, '10048, '10049, '10050, '10051, '10052>(move _560, move _561, move _562, move _563, move _564, move _568)"] ∧
    instructions fn_run.toList 439 = [.call "_558" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<(), anyhow::Error>(move _559)"] ∧
    instructions fn_run.toList 440 = [] ∧
    instructions fn_run.toList 441 = [.assign "_572" "copy (_558 as variant core::ops::control_flow::ControlFlow::Continue)._0"] ∧
    instructions fn_run.toList 442 = [] := by
  simp only [fn_run,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem edits :
    instructions fn_run.toList 455 = [.assign "_575" "&(*_1)",
      .assign "_577" "&(*_3)",
      .assign "_578" "copy _9.symbols.ld_lld",
      .assign "_579" "copy _9.relocatable",
      .assign "_576" "(move _577, move _578, move _579)",
      .assign "_580" "copy _9.noinhibit_exec",
      .assign "_582" "copy _9.shared"] ∧
    instructions fn_run.toList 457 = [.assign "_581" "const false"] ∧
    instructions fn_run.toList 458 = [.assign "_586" "copy _9.relocatable"] ∧
    instructions fn_run.toList 460 = [.assign "_585" "const true"] ∧
    instructions fn_run.toList 461 = [.assign "_588" "copy _73",
      .call "_584" "core::bool::{bool}::then_some<core::option::Option<&'10180 bald_script_sections::Sections>>[{built_in impl core::marker::Destruct for core::option::Option<&'10180 bald_script_sections::Sections>}](move _585, move _588)"] ∧
    instructions fn_run.toList 462 = [.assign "_589" "&(*_21) with_metadata(read _21.metadata)",
      .assign "_593" "&_30",
      .assign "_592" "&(*_593)",
      .call "_591" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'10347, core::option::Option<alloc::vec::Vec<bool>>, alloc::alloc::Global>(move _592)"] ∧
    instructions fn_run.toList 463 = [.assign "_590" "&(*_591) with_metadata(read _591.metadata)",
      .assign "_595" "&mut _264",
      .assign "_594" "&two-phase-mut (*_595)",
      .call "_574" "bald_elf_section_edits::check_script_discarded_references<'10389, '10390, '10391, '10392, '10393, '10394, '10395, '10396>(move _575, move _576, move _580, move _581, move _584, move _589, move _590, move _594)"] ∧
    instructions fn_run.toList 464 = [.call "_573" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<(), anyhow::Error>(move _574)"] ∧
    instructions fn_run.toList 465 = [] ∧
    instructions fn_run.toList 466 = [.assign "_598" "copy (_573 as variant core::ops::control_flow::ControlFlow::Continue)._0"] ∧
    instructions fn_run.toList 467 = [.assign "_602" "&mut _264",
      .assign "_601" "&two-phase-mut (*_602)",
      .assign "_603" "&(*_21) with_metadata(read _21.metadata)",
      .assign "_607" "&_30",
      .assign "_606" "&(*_607)",
      .call "_605" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'10473, core::option::Option<alloc::vec::Vec<bool>>, alloc::alloc::Global>(move _606)"] ∧
    instructions fn_run.toList 468 = [.assign "_604" "&(*_605) with_metadata(read _605.metadata)",
      .assign "_608" "copy _73",
      .assign "_609" "copy _9.symbols.ld_lld",
      .assign "_610" "copy _9.relocatable",
      .call "_600" "bald_elf_reserved_symbols::dynamic::bind<'10507, '10508, '10509, '10510, '10511>(move _601, move _603, move _604, move _608, move _609, move _610)"] ∧
    instructions fn_run.toList 469 = [.call "_599" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<(), anyhow::Error>(move _600)"] ∧
    instructions fn_run.toList 470 = [] ∧
    instructions fn_run.toList 471 = [.assign "_613" "copy (_599 as variant core::ops::control_flow::ControlFlow::Continue)._0"] ∧
    instructions fn_run.toList 472 = [.assign "_614" "copy _9.symbols.ld_lld"] := by
  simp only [fn_run,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem diagnosis :
    instructions fn_run.toList 477 = [.assign "_622" "copy _9.symbols.ld_lld",
      .assign "_623" "copy _9.unresolved",
      .assign "_624" "copy _9.undef_action",
      .assign "_625" "copy _9.shared",
      .assign "_626" "copy _9.no_undefined",
      .assign "_627" "&(*_12) with_metadata(read _12.metadata)",
      .assign "_621" "bald_elf_lto_diagnostics::Policy { lld: move _622, unresolved: move _623, action: move _624, shared: move _625, no_undefined: move _626, ignored: move _627 }",
      .assign "_630" "&(*_3)",
      .assign "_632" "&_264",
      .assign "_631" "&(*_632)",
      .assign "_633" "&(*_21) with_metadata(read _21.metadata)",
      .assign "_634" "&(*_10) with_metadata(read _10.metadata)",
      .assign "_636" "copy _18.enabled",
      .assign "_639" "&_30",
      .call "_638" "alloc::vec::{alloc::vec::Vec<T>}::as_slice<'10540, core::option::Option<alloc::vec::Vec<bool>>, alloc::alloc::Global>(move _639)"] ∧
    instructions fn_run.toList 478 = [.assign "_637" "&(*_638) with_metadata(read _638.metadata)",
      .call "_635" "core::bool::{bool}::then_some<&'10567 [core::option::Option<alloc::vec::Vec<bool>>]>[{built_in impl core::marker::Destruct for &'10567 [core::option::Option<alloc::vec::Vec<bool>>]}](move _636, move _637)"] ∧
    instructions fn_run.toList 479 = [.assign "_640" "move _621",
      .call "_629" "bald_elf_lto_diagnostics::check<'10597, '10598, '10599, '10600, '10601, '10602, '10603, '10604>(move _630, move _631, move _633, move _634, move _635, move _640)"] ∧
    instructions fn_run.toList 480 = [.call "_628" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<(), anyhow::Error>(move _629)"] ∧
    instructions fn_run.toList 481 = [] ∧
    instructions fn_run.toList 482 = [.assign "_643" "copy (_628 as variant core::ops::control_flow::ControlFlow::Continue)._0"] ∧
    instructions fn_run.toList 483 = [.assign "_645" "copy _18.enabled",
      .assign "_646" "copy _9.pic",
      .assign "_647" "copy _9.relocatable",
      .assign "_648" "copy _73",
      .assign "_649" "&(*_21) with_metadata(read _21.metadata)",
      .assign "_653" "&_30",
      .assign "_652" "&(*_653)",
      .call "_651" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'10622, core::option::Option<alloc::vec::Vec<bool>>, alloc::alloc::Global>(move _652)"] ∧
    instructions fn_run.toList 484 = [.assign "_650" "&(*_651) with_metadata(read _651.metadata)",
      .assign "_654" "copy _9.unresolved",
      .assign "_655" "copy _9.undef_action",
      .assign "_656" "&(*_12) with_metadata(read _12.metadata)",
      .assign "_659" "&(*_13)",
      .call "_658" "bald_dso_selection_policy::required::{bald_dso_selection_policy::required::RequiredSymbols<'a>}::early<'10628, '10632>(move _659)"] ∧
    instructions fn_run.toList 485 = [.assign "_657" "&(*_658) with_metadata(read _658.metadata)",
      .assign "_661" "copy _9.shared"] ∧
    instructions fn_run.toList 487 = [.assign "_660" "const false"] ∧
    instructions fn_run.toList 488 = [.assign "_663" "copy _9.no_undefined",
      .assign "_664" "copy _9.symbols.ld_lld",
      .assign "_665" "copy _19.strip_debug",
      .assign "_644" "bald_undefined_diagnose::UndefinedDiagnosticInputs { gc_sections: move _645, pic: move _646, relocatable: move _647, script: move _648, discarded: move _650, files: move _649, unresolved: move _654, undef_action: move _655, ignore_unresolved: move _656, require_defined: move _657, shared: move _660, no_undefined: move _663, ld_lld: move _664, debug: move _665 }",
      .assign "_667" "&(*_1)",
      .assign "_668" "&(*_3)",
      .assign "_670" "&mut _264",
      .assign "_669" "&two-phase-mut (*_670)",
      .assign "_671" "copy _644",
      .call "_666" "bald_undefined_diagnose::diagnose_live_undefined<'10662, '10663, '10664, '10665, '10666>(move _667, move _668, move _669, move _671)"] := by
  simp only [fn_run,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A fallback is meaningful only with the right explicit arms. In
particular Rust matches Err after diagnosis, not Ok. -/
theorem fallbacks :
    (fn_run.toList[52]?.join.map Block.exit) = some
      (.switch (.variant "(*_79)") [("core::option::Option::Some",53)] (some 64)) ∧
    (fn_run.toList[223]?.join.map Block.exit) = some
      (.switch (.variant "_265") [("core::option::Option::Some",224)] (some 328)) ∧
    (fn_run.toList[363]?.join.map Block.exit) = some
      (.switch (.variant "_73") [("core::option::Option::Some",364)] (some 370)) ∧
    (fn_run.toList[489]?.join.map Block.exit) = some
      (.switch (.variant "_666") [("core::result::Result::Err",490)] (some 559)) := by
  simp only [fn_run,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms fallbacks
#print axioms disabled
#print axioms withoutGc
#print axioms guards
#print axioms binder
#print axioms noMarking
#print axioms allocation
#print axioms edits
#print axioms diagnosis
end bald_undefined_diagnose.DriverResolutionState
