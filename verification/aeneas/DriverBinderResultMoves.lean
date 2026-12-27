import Control_bald_resolve_walk
import Control_bald_resolve_shards
import Control_bald_resolve_run

/-! Operands for the COMMON projection. Pin all five arguments of walk_shard,
the ownership moves from mid.shard_out, both constructors carrying the bit,
and the actual Ok place. Selectors in addition to driver.manifest:

    resolve-walk fresh *::default
    resolve-shards shard resolve_mid_exclusions::{impl * for *::{closure*}*}::call @walk_shard(
    resolve-run merge merge_mid
    resolve-run finish resolve_finish
-/
namespace bald_undefined_diagnose.DriverBinderResult
open Aeneas.Control Control_bald_resolve_walk Control_bald_resolve_shards Control_bald_resolve_run
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def select (p : List (Option Block)) (sites : List (Nat × List Nat)) :=
  sites.flatMap fun (pc,positions) =>
    positions.filterMap fun i => do
      let b ← p[pc]?.join
      b.ops[i]?

theorem freshMoves : select fn_fresh.toList
    [(3,[0]),(4,[0])] =
    [.call "_4" "core::default::{impl core::default::Default for bool}::default()",
     .assign "_0" "bald_resolve_walk::ShardNotes { undefined_types: move _1, tls_touched: move _2, positional_history: move _3, saw_common: move _4 }"] := by
  rfl

theorem shardMoves : select fn_shard.toList
    [(7,[0]),(13,[0,1,2,3,4,5,6,7,8,9]),(21,[2]),(27,[2]),(33,[1])] =
    [.call "_28" "bald_resolve_walk::{impl core::default::Default for bald_resolve_walk::ShardNotes}::default()",
     .assign "_42" "&(*(*_1)._3)",
     .assign "_41" "&(*_42)",
     .assign "_44" "&mut _21",
     .assign "_43" "&two-phase-mut (*_44)",
     .assign "_45" "&two-phase-mut (*_7) with_metadata(read _7.metadata)",
     .assign "_47" "&mut _28",
     .assign "_46" "&two-phase-mut (*_47)",
     .assign "_49" "&mut _29",
     .assign "_48" "&two-phase-mut (*_49)",
     .call "_40" "bald_resolve_walk::walk_shard<'591, '637, '638, '639, '640, '641, '642, '643, bald_resolve_walk::region::Region<'590, '591, EXCLUDE>, bald_resolve_walk::region::Clashes<'592, '591>>[bald_resolve_walk::region::{impl bald_resolve_walk::Table<'link> for bald_resolve_walk::region::Region<'_1, 'link, EXCLUDE>}<'591, '590, EXCLUDE>, bald_resolve_walk::region::{impl bald_resolve_walk::Report<'link> for bald_resolve_walk::region::Clashes<'_1, 'link>}<'591, '592>](move _41, move _43, move _45, move _46, move _48)",
     .assign "_61" "copy _28.saw_common",
     .assign "_79" "copy _61",
     .assign "_0" "bald_resolve_shard_state::ShardOut { map: move _77, errors: move _78, saw_common: move _79, positional_history: move _80, undefined: move _86, tls_candidates: move _87, marker: move _93 }"] := by
  simp only [fn_shard,Array.toList_append,List.append_assoc]
  rfl

theorem mergeMoves : select fn_merge.toList
    [(0,[2]),(15,[0,1,2]),(16,[0,1]),(17,[3]),(22,[6,9])] =
    [.assign "_5" "move _1.shard_out",
     .assign "_31" "&_5",
     .assign "_30" "&(*_31)",
     .call "_29" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'132, bald_resolve_shard_state::ShardOut<'128>, alloc::alloc::Global>(move _30)",
     .assign "_28" "&(*_29) with_metadata(read _29.metadata)",
     .call "_27" "bald_resolve_shard_state::{bald_resolve_shard_state::ShardLists}::gather<'157, '158>(move _28)",
     .assign "_26" "copy _27.has_common",
     .assign "_47" "copy _26",
     .assign "_0" "bald_resolve_shard_state::MergedResolution { name_hash_keys: move _41, globals: move _42, file_globals: move _43, shards: move _44, errors: move _45, positional_history: move _46, has_common: move _47, undefined: move _48, tls_candidates: move _49 }"] := by
  simp only [fn_merge,Array.toList_append,List.append_assoc]
  rfl

theorem finishMoves : select fn_finish.toList
    [(57,[0,1,2]),(58,[6]),(160,[7]),(167,[2]),(199,[0]),(353,[0]),(473,[2])] =
    [.assign "_127" "move _3",
     .assign "_128" "copy _92",
     .call "_126" "bald_resolve_run::merge_mid<'2326>(move _127, move _128)",
     .assign "_123" "copy _126.has_common",
     .assign "_425" "copy _123",
     .assign "_401" "bald_resolve_types::Resolution { lld_symbol_ranks: move _402, lazy_definitions: move _416, lazy_default_versions: move _417, name_hash_keys: move _418, globals: move _442, values: move _443, file_globals: move _419, shards: move _420, start_stop_defined: move _421, start_stop_renamed: move _422, linker_aliases: move _423, defsym_aliases: move _424, has_common: move _425, mixed_tls: move _426, undefined: move _429, undefined_tail: move _427, positional_history: move _430, strong_dynamic_references: move _431, absolute_assigned: move _432, fixed_assigned: move _438, moving_absolute_assigned: move _439, script_symbols: move _440, dso_name_globals: move _441, rejected_symbols: move _411, active_script_provides: move _408, script_locals: move _409, inherited_version_nodes: move _410, original_script_defs: move _403, discarded_dynamic_sizes: move _404, excluded_visibility: move _405, gc_parents: move _406, gc_dead_globals: move _407, undefined_assigned: move _412, script_sections: move _413, cross_ref_sections: move _414, debug_unwraps: move _415 }",
     .assign "_0" "core::result::Result::Ok { _0: move _401 }",
     .assign "_0" "core::result::Result::Err { _0: move _396 }",
     .call "_0" "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual<bald_resolve_types::Resolution<'1551>, anyhow::Error, anyhow::Error>[core::convert::{impl core::convert::From<T> for T}<anyhow::Error>](move _44)"] := by
  simp only [fn_finish,Array.toList_append,List.append_assoc]
  rfl

#print axioms freshMoves
#print axioms shardMoves
#print axioms mergeMoves
#print axioms finishMoves
end bald_undefined_diagnose.DriverBinderResult
