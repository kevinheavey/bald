import Control_bald_resolve_run
import Control_bald_elf_finish_resolution

/-! Normal return from the strict error arm. Check both call sites and
residual conversions, including the WithoutGc choice and all subsequent
drops up to return. The middle (merge through sort) is covered separately
by DriverMergeErrorExtract. -/
namespace LinkReference.Equivalence.DriverClashNative
open Aeneas.Control Control_bald_resolve_run Control_bald_elf_finish_resolution
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def cleanup (p : List (Option Block)) (pc : Nat) : Nat → Bool
  | 0 => false
  | n+1 => match p[pc]?.join with
    | some ⟨[],.ret⟩ => true
    | some ⟨[],.jump k⟩ | some ⟨[.drop _],.jump k⟩ => cleanup p k n
    | _ => false

def finishPath : Prop :=
  ([0, 1, 3, 4, 5, 6, 7, 8, 351, 352, 353] : List Nat).map (fun i => fn_finish.toList[i]?.join) = [
    some ⟨[.assign "_5" "copy _4.options",
      .assign "_6" "copy _4.storage",
      .assign "_7" "copy _4.files",
      .assign "_8" "copy _4.dsos",
      .assign "_9" "copy _4.needed",
      .assign "_10" "copy _4.dynamic",
      .assign "_11" "copy _4.undefined",
      .assign "_12" "copy _4.just_symbols",
      .assign "_13" "copy _4.script_symbols",
      .assign "_14" "copy _4.script_reads",
      .assign "_15" "copy _4.phys_start_stop",
      .assign "_16" "copy _4.version_script",
      .mention "_ = (*_5)",
      .assign "_17" "copy (*_5).lto_ir",
      .assign "_18" "copy (*_5).has_lto",
      .assign "_19" "copy (*_5).lazy_definitions",
      .assign "_20" "copy (*_5).lazy_default_versions",
      .assign "_21" "copy (*_5).shared",
      .assign "_22" "copy (*_5).magic",
      .assign "_23" "copy (*_5).pic",
      .assign "_24" "copy (*_5).relocatable",
      .assign "_25" "copy (*_5).allow_multiple_definitions",
      .assign "_26" "copy (*_5).noinhibit_exec",
      .assign "_27" "copy (*_5).lld_duplicates",
      .assign "_28" "copy (*_5).defsyms",
      .assign "_29" "copy (*_5).defsym_aliases",
      .assign "_30" "copy (*_5).symbols",
      .assign "_31" "copy (*_5).wrap",
      .assign "_32" "copy (*_5).script",
      .assign "_33" "copy _24"], .switch (.value "move _33") [("true", 9), ("false", 1)] none⟩,
    some ⟨[.assign "_37" "&_3",
      .assign "_36" "&(*_37)",
      .assign "_38" "&(*_7) with_metadata(read _7.metadata)",
      .assign "_39" "copy _30.ld_lld",
      .assign "_41" "copy _23"], .switch (.value "move _41") [("true", 2), ("false", 3)] none⟩,
    some ⟨[.assign "_40" "const false"], .jump 4⟩,
    some ⟨[.call "_35" "bald_elf_reserved_symbols::check_table_bases<'1252, '1253, '1254, '1255>(move _36, move _38, move _39, move _40)"], .jump 5⟩,
    some ⟨[.call "_34" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<(), anyhow::Error>(move _35)"], .jump 6⟩,
    some ⟨[], .switch (.variant "_34") [("core::ops::control_flow::ControlFlow::Continue", 7), ("core::ops::control_flow::ControlFlow::Break", 473)] none⟩,
    some ⟨[.assign "_45" "copy (_34 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      .drop "conditional_drop[core::ops::control_flow::ControlFlow::{impl core::marker::Destruct for core::ops::control_flow::ControlFlow<B, C>}::drop_glue<'1549, core::result::Result<!, anyhow::Error>, ()>] _34 -> bb8 (unwind: bb487)"], .jump 8⟩,
    some ⟨[], .jump 9⟩,
    some ⟨[.assign "_398" "&(*_2)",
      .assign "_399" "move _290",
      .assign "_400" "copy _30.ld_lld",
      .call "_397" "bald_args_diagnostics::{bald_args_diagnostics::Diagnostics}::definition_errors<'4864>(move _398, move _399, move _400)"], .jump 352⟩,
    some ⟨[.call "_396" "bald_error::resolution<alloc::string::String>[core::convert::{impl core::convert::Into<U> for T}<alloc::string::String, alloc::string::String>[core::convert::{impl core::convert::From<T> for T}<alloc::string::String>]](move _397)"], .jump 353⟩,
    some ⟨[.assign "_0" "core::result::Result::Err { _0: move _396 }",
      .drop "conditional_drop[anyhow::Error::{impl core::marker::Destruct for anyhow::Error}::drop_glue<'4881>] _396 -> bb354 (unwind: bb390)"], .jump 354⟩] ∧
  cleanup fn_finish.toList 354 40 = true

theorem finishChecked : finishPath := by
  unfold finishPath
  simp only [fn_finish,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl⟩

#print axioms finishChecked

/-- With eh_frame_hdr off, all intervening calls on the normal path
fall through. In particular none tests another Result. -/
private def linear (p : List (Option Block)) (pc : Nat) : Nat → Bool
  | 0 => pc == 32
  | n+1 => match p[pc]?.join with
    | some ⟨_,.jump k⟩ => linear p k n
    | _ => false

def bindPath : Prop :=
  ([0, 1, 32, 33, 34, 129] : List Nat).map (fun i => fn_bind.toList[i]?.join) = [
    some ⟨[.assign "_3" "noretag move _2.0",
      .assign "_4" "noretag move _2.1",
      .assign "_6" "copy (*(*_1)._0)",
      .call "_5" "bald_layout_bin_names::{bald_layout_bin_names::SyntheticPolicy}::eh_frame_hdr(move _6)"], .jump 1⟩,
    some ⟨[], .switch (.value "move _5") [("true", 2), ("false", 19)] none⟩,
    some ⟨[.assign "_79" "copy (*(*_1)._12)",
      .assign "_34" "bald_resolve_run::ResolveInputs { options: move _35, version_script: move _79, storage: move _37, excluded_libraries: move _40, excluded_lto: move _47, files: move _50, discarded: move _51, orphans: move _55, needed: move _57, dsos: move _56, dynamic: move _61, undefined: move _63, just_symbols: move _64, script_symbols: move _71, script_reads: move _75, phys_start_stop: move _77 }",
      .call "_30" "bald_resolve_run::resolve_finish<'4474, '4475, '4476, '4477>(move _31, move _32, move _33, move _34)"], .jump 33⟩,
    some ⟨[.call "_29" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<bald_resolve_types::Resolution<'4479>, anyhow::Error>(move _30)"], .jump 34⟩,
    some ⟨[], .switch (.variant "_29") [("core::ops::control_flow::ControlFlow::Continue", 35), ("core::ops::control_flow::ControlFlow::Break", 129)] none⟩,
    some ⟨[.assign "_80" "move (_29 as variant core::ops::control_flow::ControlFlow::Break)._0",
      .assign "_81" "move _80",
      .call "_0" "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual<bald_resolve_types::Resolution<'4503>, anyhow::Error, anyhow::Error>[core::convert::{impl core::convert::From<T> for T}<anyhow::Error>](move _81)"], .jump 130⟩] ∧
  linear fn_bind.toList 19 13 = true ∧
  cleanup fn_bind.toList 130 40 = true

theorem bindChecked : bindPath := by
  unfold bindPath
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl⟩

#print axioms bindChecked

def runPath : Prop :=
  ([141, 142, 143, 144, 153] : List Nat).map (fun i => fn_run.toList[i]?.join) = [
    some ⟨[.assign "_289" "move (_243 as variant bald_elf_finish_resolution::resolution::ResolveArm::WithoutGc)._0",
      .assign "_293" "&mut _174",
      .assign "_295" "&(*_1)",
      .assign "_296" "move _289",
      .assign "_294" "(move _295, move _296)",
      .call "_292" "bald_elf_finish_resolution::resolution::run::{impl core::ops::function::FnMut<(&'_39 bald_par::Par, bald_resolve_shards::ResolveMid<'_5>), core::result::Result<bald_resolve_types::Resolution<'_6>, anyhow::Error>> for bald_elf_finish_resolution::resolution::run::{closure#7}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14, '_15, '_16, '_17, '_18, '_19, '_20, '_21, '_22, '_23, '_24, '_25, '_26, '_27, '_28, '_29, '_30, '_31, '_32, '_33, '_34, '_35, '_36, '_37, '_38>}::call_mut<'8711, '8712, '8713, '8714, '8715, '8716, '8717, '8718, '8719, '8720, '8721, '8722, '8723, '8724, '8725, '8726, '8727, '8728, '8729, '8730, '8731, '8732, '8733, '8734, '8735, '8736, '8737, '8738, '8739, '8740, '8741, '8742, '8743, '8744, '8745, '8746, '8747, '8748, '8749, '8750, '8793>(move _293, move _294)"], .jump 142⟩,
    some ⟨[.drop "conditional_drop[bald_resolve_shards::ResolveMid::{impl core::marker::Destruct for bald_resolve_shards::ResolveMid<'link>}::drop_glue<'8810, '8811>] _296 -> bb143 (unwind: bb164)"], .jump 143⟩,
    some ⟨[.call "_291" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<bald_resolve_types::Resolution<'8922>, anyhow::Error>(move _292)"], .jump 144⟩,
    some ⟨[], .switch (.variant "_291") [("core::ops::control_flow::ControlFlow::Continue", 145), ("core::ops::control_flow::ControlFlow::Break", 153)] none⟩,
    some ⟨[.assign "_297" "move (_291 as variant core::ops::control_flow::ControlFlow::Break)._0",
      .assign "_298" "move _297",
      .call "_0" "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual<bald_elf_finish_resolution::resolution::ResolutionOutput<'9030>, anyhow::Error, anyhow::Error>[core::convert::{impl core::convert::From<T> for T}<anyhow::Error>](move _298)"], .jump 154⟩] ∧
  cleanup fn_run.toList 154 40 = true

theorem runChecked : runPath := by
  unfold runPath
  simp only [fn_run,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl⟩

#print axioms runChecked

end LinkReference.Equivalence.DriverClashNative
