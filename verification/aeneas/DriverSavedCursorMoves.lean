import Control_bald_resolve_run

/-! The normal MIR projection of the GNU cursor route. The two vectors
are distinct. Gather supplies the list of candidates, while the saved
tail measures the post-settlement global vector. Check the captures of
the FnOnce body as well as the call site. The view assumes GNU, empty
wrap and empty orphans. Execution of with_arena, library calls and the
effect of Pending.apply are value-level obligations outside this CFG. -/
namespace LinkReference.Equivalence.DriverSavedCursor
open Aeneas.Control Control_bald_resolve_run

set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

private def select (p : List (Option Block)) (sites : List (Nat × List Nat)) :=
  sites.flatMap fun (pc,positions) =>
    positions.filterMap fun i => do
      let b ← p[pc]?.join
      b.ops[i]?


private def gatherMoves : Prop :=
  select fn_merge.toList
    [(0,[1,2,6,7,8]),
     (3,[0,1]),
     (4,[0]),
     (5,[0,1,2,3]),
     (6,[0,1]),
     (7,[0,1]),
     (15,[0,1,2]),
     (16,[0,1]),
     (17,[1]),
     (22,[1,7,9])] =
    [.assign "_4" "move _1.globals",
     .assign "_5" "move _1.shard_out",
     .assign "_10" "&two-phase-mut _4",
     .assign "_11" "copy _2",
     .call "_9" "alloc::vec::{alloc::vec::Vec<T>}::reserve<'91, bald_resolve_types::Global<'87>, alloc::alloc::Global>(move _10, move _11)",
     .assign "_17" "&_4",
     .call "_16" "alloc::vec::{alloc::vec::Vec<T>}::capacity<'116, bald_resolve_types::Global<'112>, alloc::alloc::Global>(move _17)",
     .call "_15" "alloc::vec::{alloc::vec::Vec<T>}::with_capacity<bald_resolve_types::Global<'0>>(move _16)",
     .assign "_19" "&two-phase-mut _15",
     .assign "_21" "&mut _4",
     .assign "_20" "&two-phase-mut (*_21)",
     .call "_18" "alloc::vec::{alloc::vec::Vec<T>}::append<'148, '149, bald_resolve_types::Global<'142>, alloc::alloc::Global>(move _19, move _20)",
     .assign "_22" "move _15",
     .drop "conditional_drop[alloc::vec::Vec::{impl core::marker::Destruct for alloc::vec::Vec<T>}::drop_glue<'172, bald_resolve_types::Global<'171>, alloc::alloc::Global>] _4 -> bb7 (unwind: bb10)",
     .assign "_4" "move _22",
     .drop "conditional_drop[alloc::vec::Vec::{impl core::marker::Destruct for alloc::vec::Vec<T>}::drop_glue<'178, bald_resolve_types::Global<'177>, alloc::alloc::Global>] _22 -> bb8 (unwind: bb12)",
     .assign "_31" "&_5",
     .assign "_30" "&(*_31)",
     .call "_29" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'132, bald_resolve_shard_state::ShardOut<'128>, alloc::alloc::Global>(move _30)",
     .assign "_28" "&(*_29) with_metadata(read _29.metadata)",
     .call "_27" "bald_resolve_shard_state::{bald_resolve_shard_state::ShardLists}::gather<'157, '158>(move _28)",
     .assign "_24" "move _27.undefined",
     .assign "_42" "move _4",
     .assign "_48" "move _24",
     .assign "_0" "bald_resolve_shard_state::MergedResolution { name_hash_keys: move _41, globals: move _42, file_globals: move _43, shards: move _44, errors: move _45, positional_history: move _46, has_common: move _47, undefined: move _48, tls_candidates: move _49 }"]

private theorem gatherMovesChecked : gatherMoves := by
  simp only [gatherMoves,fn_merge,Array.toList_append,List.append_assoc]
  rfl

private def intoRest : Prop :=
  select fn_finish.toList
    [(0,[0,1,23,24,26,27]),
     (57,[0,1,2]),
     (58,[0,1,3,7]),
     (59,[0]),
     (60,[0,1]),
     (61,[0]),
     (62,[0,1]),
     (68,[0]),
     (72,[0,1,2,3,4,5,6,7,8]),
     (73,[0]),
     (74,[0,1]),
     (75,[0,1]),
     (105,[2,4,7,8,10,11]),
     (106,[0]),
     (110,[0,1]),
     (121,[0,1,2,3,4,5,6,7,8,9,10,11,12])] =
    [.assign "_5" "copy _4.options",
     .assign "_6" "copy _4.storage",
     .assign "_27" "copy (*_5).lld_duplicates",
     .assign "_28" "copy (*_5).defsyms",
     .assign "_30" "copy (*_5).symbols",
     .assign "_31" "copy (*_5).wrap",
     .assign "_127" "move _3",
     .assign "_128" "copy _92",
     .call "_126" "bald_resolve_run::merge_mid<'2326>(move _127, move _128)",
     .assign "_117" "copy _126.name_hash_keys",
     .assign "_118" "move _126.globals",
     .assign "_120" "move _126.shards",
     .assign "_124" "move _126.undefined",
     .call "_129" "bald_resolve_types::{impl core::default::Default for bald_resolve_types::GlobalValues}::default()",
     .assign "_131" "&_118",
     .call "_130" "alloc::vec::{alloc::vec::Vec<T>}::len<'2349, bald_resolve_types::Global<'2345>, alloc::alloc::Global>(move _131)",
     .assign "_132" "copy _27",
     .assign "_134" "&(*_31) with_metadata(read _31.metadata)",
     .call "_133" "core::slice::{[T]}::is_empty<'2356, alloc::string::String>(move _134)",
     .assign "_148" "copy _30.ld_lld",
     .assign "_169" "copy _30.ld_lld",
     .assign "_171" "&_120",
     .assign "_172" "&(*_117)",
     .assign "_173" "&mut _118",
     .assign "_174" "&(*_7) with_metadata(read _7.metadata)",
     .assign "_175" "&(*_11) with_metadata(read _11.metadata)",
     .assign "_176" "&(*_31) with_metadata(read _31.metadata)",
     .assign "_170" "bald_resolve_run::resolve_finish::{closure#9} { _0: move _171, _1: move _172, _2: move _173, _3: move _174, _4: move _175, _5: move _176 }",
     .call "_168" "core::bool::{bool}::then<core::option::Option<alloc::vec::Vec<bald_script_name::Name>>, bald_resolve_run::resolve_finish::{closure#9}<'2793, '2794, '2795, '2796, '2797, '2798, '2799, '2800, '2801, '2802, '2803, '2804, '2805, '2806>>[bald_resolve_run::resolve_finish::{impl core::ops::function::FnOnce<(), core::option::Option<alloc::vec::Vec<bald_script_name::Name>>> for bald_resolve_run::resolve_finish::{closure#9}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13>}<'2793, '2794, '2795, '2796, '2797, '2798, '2799, '2800, '2801, '2802, '2803, '2804, '2805, '2806>, {built_in impl core::marker::Destruct for bald_resolve_run::resolve_finish::{closure#9}<'2793, '2794, '2795, '2796, '2797, '2798, '2799, '2800, '2801, '2802, '2803, '2804, '2805, '2806>}](move _169, move _170)",
     .call "_167" "core::option::{core::option::Option<core::option::Option<T>>}::flatten<alloc::vec::Vec<bald_script_name::Name>>(move _168)",
     .assign "_179" "&_167",
     .call "_178" "core::option::{core::option::Option<T>}::as_deref<'2942, alloc::vec::Vec<bald_script_name::Name>, [bald_script_name::Name]>[alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}<bald_script_name::Name, alloc::alloc::Global>](move _179)",
     .assign "_180" "&(*_11) with_metadata(read _11.metadata)",
     .call "_177" "core::option::{core::option::Option<T>}::unwrap_or<&'2947 [bald_script_name::Name]>[{built_in impl core::marker::Destruct for &'2947 [bald_script_name::Name]}](move _178, move _180)",
     .assign "_256" "copy _4",
     .assign "_259" "copy _181",
     .assign "_258" "bald_resolve_run::steps::Facts { may_version: move _259, executable_start: move _260, standard_symbols: move _261 }",
     .assign "_262" "&(*_117)",
     .assign "_264" "copy _130",
     .assign "_265" "move _124",
     .call "_271" "bald_resolve_symver::dynamic_defaults::{impl core::default::Default for bald_resolve_symver::dynamic_defaults::Pending}::default()",
     .assign "_253" "bald_resolve_run::steps::Rest { par: move _254, diagnostics: move _255, inputs: move _256, script_layout: move _257, facts: move _258, keys: move _262, installer: move _263, first: move _264, undefined: move _265, file_globals: move _266, errors: move _267, positional_history: move _268, tls_candidates: move _269, injected: move _270, dynamic_defaults: move _271, classified: move _272, linker_aliases: move _273, alias_globals: move _274 }",
     .drop "conditional_drop[alloc::vec::Vec::{impl core::marker::Destruct for alloc::vec::Vec<T>}::drop_glue<'4123, bald_input_types::GlobalId, alloc::alloc::Global>] _274 -> bb111 (unwind: bb423)",
     .assign "_276" "copy _63",
     .assign "_277" "&(*_28) with_metadata(read _28.metadata)",
     .assign "_278" "&(*_177) with_metadata(read _177.metadata)",
     .assign "_275" "bald_resolve_assign::order::Plan { bounds: move _276, numbers: move _277, forced: move _278 }",
     .assign "_280" "&(*_6)",
     .assign "_282" "&mut _120",
     .assign "_283" "&mut _118",
     .assign "_284" "&mut _129",
     .assign "_285" "&(*_117)",
     .assign "_286" "&_275",
     .assign "_287" "&mut _253",
     .assign "_281" "bald_resolve_run::resolve_finish::{closure#14} { _0: move _282, _1: move _283, _2: move _284, _3: move _285, _4: move _286, _5: move _287 }",
     .call "_279" "bald_input_storage::{bald_input_storage::LinkStorage}::with_arena<'4261, (), bald_resolve_run::resolve_finish::{closure#14}<'4262, '4263, '4264, '4265, '4261, '4267, '4268, '4269, '4270, '4271, '4272, '4273, '4274, '4275, '4276, '4277>>[for<'arena, '_1_1 where 'arena: '_1_1> bald_resolve_run::resolve_finish::{impl core::ops::function::FnOnce<(&'_16 mut bald_input_storage::LinkArena<'_17, '_4>,), ()> for bald_resolve_run::resolve_finish::{closure#14}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14, '_15>}<'4262, '4263, '4264, '4265, '4261, '4267, '4268, '4269, '4270, '4271, '4272, '4273, '4274, '4275, '4276, '4277, '4294, '4295>](move _280, move _281)"]

private theorem intoRestChecked : intoRest := by
  simp only [intoRest,fn_finish,Array.toList_append,List.append_assoc]
  rfl

private def settlementCall : Prop :=
  select fn_settlement.toList
    [(0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13])] =
    [.assign "_3" "noretag move _2.0",
     .assign "_5" "&two-phase-mut (*_3)",
     .assign "_7" "&mut (*_1._0)",
     .assign "_6" "&two-phase-mut (*_7)",
     .assign "_9" "&mut (*_1._1)",
     .assign "_8" "&two-phase-mut (*_9)",
     .assign "_11" "&mut (*_1._2)",
     .assign "_10" "&two-phase-mut (*_11)",
     .assign "_12" "&(*_1._3)",
     .assign "_14" "&(*_1._4)",
     .assign "_13" "&(*_14)",
     .assign "_16" "&mut (*_1._5)",
     .assign "_15" "&two-phase-mut (*_16)",
     .call "_4" "bald_resolve_assign::order::settle<'109, '143, '144, '145, '146, '147, '148, '149, '150, '151, bald_resolve_run::steps::Rest<'108, '109>>[bald_resolve_run::steps::{impl bald_resolve_assign::order::Others<'link> for bald_resolve_run::steps::Rest<'_1, 'link>}<'109, '108>](move _5, move _6, move _8, move _10, move _12, move _13, move _15)"]

private theorem settlementCallChecked : settlementCall := by
  rfl

private def fromRest : Prop :=
  select fn_finish.toList
    [(122,[0,1,4,6]),
     (123,[0,1]),
     (130,[0,1,2,3,4]),
     (131,[0,1,2,3]),
     (132,[10,11]),
     (160,[9,10]),
     (161,[0]),
     (167,[0,2]),
     (199,[0,1]),
     (353,[0]),
     (473,[2])] =
    [.assign "_288" "move _253.undefined",
     .assign "_289" "move _253.file_globals",
     .assign "_292" "move _253.tls_candidates",
     .assign "_294" "move _253.dynamic_defaults",
     .assign "_307" "&(*_4.orphans) with_metadata(read _4.orphans.metadata)",
     .call "_306" "core::slice::{[T]}::is_empty<'4407, (bald_input_types::FileId, u32)>(move _307)",
     .assign "_327" "move _294",
     .assign "_328" "&(*_1)",
     .assign "_334" "&mut _118",
     .assign "_333" "&mut (*_334)",
     .call "_332" "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut<'4436, bald_resolve_types::Global<'4432>, alloc::alloc::Global>(move _333)",
     .assign "_331" "&mut (*_332) with_metadata(read _332.metadata)",
     .assign "_336" "&mut _129",
     .assign "_335" "&mut (*_336)",
     .assign "_330" "(move _331, move _335)",
     .assign "_329" "bald_resolve_symver::dynamic_defaults::BoundInputs { globals: move _330, file_globals: move _337, files: move _341, dsos: move _342, shards: move _343, name_hash_keys: move _345, tls_candidates: move _346, dynamic_references: move _348 }",
     .call "_326" "bald_resolve_symver::dynamic_defaults::{bald_resolve_symver::dynamic_defaults::Pending}::apply<'4512, '4513, '4514>(move _327, move _328, move _329)",
     .assign "_428" "&_118",
     .call "_427" "alloc::vec::{alloc::vec::Vec<T>}::len<'4892, bald_resolve_types::Global<'4888>, alloc::alloc::Global>(move _428)",
     .assign "_429" "move _288",
     .assign "_442" "move _118",
     .assign "_401" "bald_resolve_types::Resolution { lld_symbol_ranks: move _402, lazy_definitions: move _416, lazy_default_versions: move _417, name_hash_keys: move _418, globals: move _442, values: move _443, file_globals: move _419, shards: move _420, start_stop_defined: move _421, start_stop_renamed: move _422, linker_aliases: move _423, defsym_aliases: move _424, has_common: move _425, mixed_tls: move _426, undefined: move _429, undefined_tail: move _427, positional_history: move _430, strong_dynamic_references: move _431, absolute_assigned: move _432, fixed_assigned: move _438, moving_absolute_assigned: move _439, script_symbols: move _440, dso_name_globals: move _441, rejected_symbols: move _411, active_script_provides: move _408, script_locals: move _409, inherited_version_nodes: move _410, original_script_defs: move _403, discarded_dynamic_sizes: move _404, excluded_visibility: move _405, gc_parents: move _406, gc_dead_globals: move _407, undefined_assigned: move _412, script_sections: move _413, cross_ref_sections: move _414, debug_unwraps: move _415 }",
     .assign "_0" "core::result::Result::Ok { _0: move _401 }",
     .drop "conditional_drop[bald_resolve_types::Resolution::{impl core::marker::Destruct for bald_resolve_types::Resolution<'link>}::drop_glue<'5183, '5184>] _401 -> bb200 (unwind: bb390)",
     .assign "_0" "core::result::Result::Err { _0: move _396 }",
     .call "_0" "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual<bald_resolve_types::Resolution<'1551>, anyhow::Error, anyhow::Error>[core::convert::{impl core::convert::From<T> for T}<anyhow::Error>](move _44)"]

private theorem fromRestChecked : fromRest := by
  simp only [fromRest,fn_finish,Array.toList_append,List.append_assoc]
  rfl

private def guards : Prop :=
  ([63,68,124] : List Nat).filterMap (fun pc =>
    (fn_finish.toList[pc]?.join).map Block.exit) =
    [.switch (.value "move _133") [("true",64),("false",65)] none,
     .switch (.value "move _148") [("true",69),("false",72)] none,
     .switch (.value "move _306") [("true",125),("false",126)] none]

private theorem guardsChecked : guards := by
  simp only [guards,fn_finish,Array.toList_append,List.append_assoc]
  rfl

private def watch (sites : List Nat) : View Nat where
  emit pc _ := if pc ∈ sites then [pc] else []

def finishView : View Nat :=
  { watch [57,58,59,60,61,66,68,70,72,73,74,75,105,106,110,121,122,123,124,128,
           130,131,132,160,161,167,199,353,473] with
    onEdge := fun pc choice => match pc,choice with
      | 63,.arm "false" | 68,.arm "true" | 124,.arm "false" => none
      | _,_ => some [] }

private def commonPath : List Nat :=
  [57,58,59,60,61,68,72,73,74,75,105,106,110,121,122,123,124,130,131,132]

def successPath := commonPath ++ [160,161,167,199]

private theorem finishTrace : traces fn_finish finishView 450 =
    some [[473],commonPath ++ [353],successPath] := by rfl

private def mergeView := watch [0,3,4,5,6,7,15,16,17,22]
private def mergePaths : List (List Nat) := [[0,15,16,17,22],[0,3,4,5,6,7,15,16,17,22]]

private theorem mergeTrace : traces fn_merge mergeView 100 = some mergePaths := by rfl

private theorem settleTrace : traces fn_settlement (watch [0]) 8 = some [[0]] := by rfl

def Transfers : Prop :=
  gatherMoves ∧ intoRest ∧ settlementCall ∧ fromRest ∧ guards ∧
  (∀ word, Returns fn_merge mergeView word ↔ word ∈ mergePaths) ∧
  (∀ word, Returns fn_settlement (watch [0]) word ↔ word ∈ [[0]]) ∧
  (∀ word, Returns fn_finish finishView word ↔ word ∈ [[473],commonPath ++ [353],successPath])

theorem transfers : Transfers :=
  ⟨gatherMovesChecked, intoRestChecked, settlementCallChecked, fromRestChecked, guardsChecked,
   traces_exact mergeTrace, traces_exact settleTrace, traces_exact finishTrace⟩

theorem success {word} (ran : Returns fn_finish finishView word) (ok : 199 ∈ word) :
    word = successPath := by
  have h := (traces_exact finishTrace word).mp ran
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | h
  · simp at ok
  · simp [commonPath] at ok
  · exact h

theorem successful : 199 ∈ successPath := by decide

theorem reachable : Returns fn_finish finishView successPath :=
  (traces_exact finishTrace _).mpr (by simp)

#print axioms transfers
#print axioms success
#print axioms successful
#print axioms reachable
end LinkReference.Equivalence.DriverSavedCursor
