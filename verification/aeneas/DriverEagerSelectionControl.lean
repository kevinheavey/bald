import ControlChunks
import Control_bald_resolve_extract
import Control_bald_resolve_extract_expressions

/-! Normal ULLBC control and typed writes. Track provenance only for the early
return. Calls are interpreted at their indicated interface, assuming normal
return for storage accessors, drops and unused bookkeeping. No semantics for
the slow path, unwinding, allocation failure or callback internals. -/

namespace LinkReference.Equivalence.DriverEagerSelection.Control
open Aeneas.Control Aeneas.Control.Data Control_bald_resolve_extract
  Control_bald_resolve_extract_expressions

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

open Observe

def pages := chunks% fn_engine

theorem pages_exact : flatten pages = fn_engine := by rfl

abbrev Answers := List (Test × String)
abbrev Trace := List (Nat × List Write)

/-- Follow the extracted normal edges using the named tests, returning every
typed write in execution order. Missing blocks, tests out of order, leftover
answers, unknown labels and exits other than return all fail. -/
def trace (block : Nat → Option Block) (writes : Table) :
    Nat → Nat → Answers → Option Trace
  | 0, _, _ => none
  | fuel + 1, pc, answers => do
    let b ← block pc
    let row ← writes.row? pc
    let tail ← match b.exit with
      | .jump j => trace block writes fuel j answers
      | .switch t cases _ => do
        let (u, label) :: rest := answers | none
        guard (u == t)
        trace block writes fuel (← cases.lookup label) rest
      | .ret => if answers.isEmpty then some [] else none
      | .abort => none
    return (pc, row) :: tail

def run (p : Program) (t : Table) (answers : Answers) : Option Trace :=
  trace (fun i => p[i]?.join) t 40 0 answers

def continued (p : String) : Test × String :=
  (.variant p, "core::ops::control_flow::ControlFlow::Continue")

def engineTests (allLive noExterns provisional : Bool) : Answers :=
  [continued "_18", continued "_40", (.value "move _57", toString allLive),
    (.value "move _64", toString noExterns), (.value "move _67", toString provisional)]

def wrapperTests (empty : Bool) : Answers :=
  [continued "_24", (.value "move _39", toString empty)]

def prepareTests : Answers := [(.variant "_5", "core::option::Option::None")]

-- Expected typed rows on each path. Keep the argument order and local
-- identities, including both occurrences of the input slice and every
-- assignment to the returned values. A new call or write also changes the trace.
def predicateWrites : Trace :=
  [(0, [⟨"_3", .use (.move "_2.0" .other)⟩,
     ⟨"_0", .use (.copy "(*_3)" .bool)⟩])]

def prepareWrites : Trace :=
  [(0, [⟨"_6", .use (.copy "_3" .other)⟩,
     ⟨"_8", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
     ⟨"_9", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
     ⟨"_7", .construct "bald_resolve_extract_expressions::prepare::{closure}<'40, '43, '44, '45, '46, '47, '48, T, T2>[TraitClause0, for<'_0_1> TraitClause1<'42>]" none
       [(.move "_8" .other), (.move "_9" .other)]⟩,
     ⟨"_5", .call "core::option::{core::option::Option<T>}::filter"
       [(.move "_6" .other), (.move "_7" .other)]⟩]),
   (1, []),
   (2, [⟨"_16", .construct "core::option::Option<bald_resolve_extract_types::expressions::Plan>" (some 0) []⟩,
     ⟨"_0", .construct "core::result::Result<core::option::Option<bald_resolve_extract_types::expressions::Plan>, anyhow::Error>" (some 0)
       [(.move "_16" .other)]⟩]),
   (3, []),
   (7, []),
   (8, [])]

def engineWrites : Trace :=
  [(0, [⟨"_12", .other "&_9"⟩,
     ⟨"_11", .call "core::option::{core::option::Option<T>}::is_some"
       [(.move "_12" .other)]⟩]),
   (1, [⟨"_14", .use (.copy "_9" .other)⟩,
     ⟨"_16", .other "&_4.expressions"⟩,
     ⟨"_15", .construct "bald_resolve_extract::engine::select::{closure}<'6225, '6227, '6228, '6229, '6230, '6231, '6232, '6233, '6234, '6235, '6236, '6237, '6238, '6239, T>" none
       [(.move "_16" .other)]⟩,
     ⟨"_13", .call "core::option::{core::option::Option<T>}::unwrap_or_else"
       [(.move "_14" .other), (.move "_15" .other)]⟩]),
   (2, [⟨"_20", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
     ⟨"_21", .other "&(*_4.undefined) with_metadata(read _4.undefined.metadata)"⟩,
     ⟨"_22", .use (.copy "_4.expressions" .other)⟩,
     ⟨"_24", .other "&_4"⟩,
     ⟨"_25", .other "&(*_1)"⟩,
     ⟨"_26", .other "&(*_2)"⟩,
     ⟨"_27", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
     ⟨"_28", .other "&_5"⟩,
     ⟨"_29", .other "&(*_13) with_metadata(read _13.metadata)"⟩,
     ⟨"_30", .other "&_10"⟩,
     ⟨"_23", .construct "bald_resolve_extract::engine::select::{closure#1}<'6492, '6494, '6495, '6496, '6497, '6498, '6499, '6500, '6501, '6502, '6503, '6504, '6505, '6506, '6507, '6508, '6509, '6510, '6511, '6512, '6513, '6514, T>" none
       [(.move "_24" .other), (.move "_25" .other), (.move "_26" .other), (.move "_27" .other), (.move "_28" .other), (.move "_29" .other), (.move "_30" .other)]⟩,
     ⟨"_19", .call "bald_resolve_extract_expressions::prepare"
       [(.move "_20" .other), (.move "_21" .other), (.move "_22" .other), (.move "_23" .other)]⟩]),
   (3, [⟨"_18", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"
       [(.move "_19" .other)]⟩]),
   (4, []),
   (5, [⟨"_33", .use (.move "(_18 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
     ⟨"_17", .use (.move "_33" .other)⟩]),
   (6, []),
   (7, [⟨"_37", .other "&_17"⟩,
     ⟨"_36", .call "core::option::{core::option::Option<T>}::as_ref"
       [(.move "_37" .other)]⟩]),
   (8, [⟨"_38", .use (.copy "_4.expressions" .other)⟩,
     ⟨"_35", .call "core::option::{core::option::Option<T>}::or"
       [(.move "_36" .other), (.move "_38" .other)]⟩]),
   (9, [⟨"_34", .construct "bald_resolve_extract_types::Roots<'6842>" none
       [(.copy "_4.excluded_libraries" .other), (.move "_35" .other), (.copy "_4.undefined" .other), (.copy "_4.definitions" .other), (.copy "_4.forced" .other), (.copy "_4.wrap" .other), (.copy "_4.lto" .other), (.copy "_4.ld_lld" .bool), (.copy "_4.record_load_order" .bool), (.copy "_4.keep_commons" .bool), (.copy "_4.skip_backward" .bool), (.copy "_4.skip_backward_from_dsos" .bool)]⟩,
     ⟨"_44", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
     ⟨"_43", .call "core::slice::{[T]}::len"
       [(.move "_44" .other)]⟩]),
   (10, [⟨"_42", .call "core::convert::num::ptr_try_from_impls::{impl core::convert::TryFrom<usize, core::num::error::TryFromIntError> for u32}::try_from"
       [(.move "_43" .usize)]⟩]),
   (11, [⟨"_45", .construct "bald_resolve_extract::engine::select::{closure#2}<'6847, '6849, '6850, '6851, '6852, '6853, '6854, '6855, '6856, '6857, '6858, T>" none []⟩,
     ⟨"_41", .call "core::result::{core::result::Result<T, E>}::map_err"
       [(.move "_42" .other), (.move "_45" .other)]⟩]),
   (12, [⟨"_40", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"
       [(.move "_41" .other)]⟩]),
   (13, []),
   (14, [⟨"_48", .use (.copy "(_40 as variant core::ops::control_flow::ControlFlow::Continue)._0" .u32)⟩,
     ⟨"_39", .use (.copy "_48" .u32)⟩]),
   (15, [⟨"_54", .other "&(*_2)"⟩,
     ⟨"_53", .call "bald_input_storage::{impl core::ops::deref::Deref<bald_arena_core::StorageOwner> for bald_input_storage::LinkStorage}::deref"
       [(.move "_54" .other)]⟩]),
   (16, [⟨"_52", .other "&(*_53)"⟩,
     ⟨"_51", .call "bald_arena_core::{bald_arena_core::StorageOwner}::name_hash"
       [(.move "_52" .other)]⟩]),
   (17, [⟨"_50", .other "&(*_51)"⟩,
     ⟨"_49", .call "bald_input_name::{bald_input_name::NameHashContext}::keys"
       [(.move "_50" .other)]⟩]),
   (18, [⟨"_56", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
     ⟨"_55", .call "bald_resolve_extract_types::eager_inputs"
       [(.move "_56" .other)]⟩]),
   (19, [⟨"_62", .other "&_55"⟩,
     ⟨"_61", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
       [(.move "_62" .other)]⟩]),
   (20, [⟨"_60", .other "&(*_61) with_metadata(read _61.metadata)"⟩,
     ⟨"_59", .call "core::slice::{[T]}::iter"
       [(.move "_60" .other)]⟩]),
   (21, [⟨"_58", .other "&two-phase-mut _59"⟩,
     ⟨"_63", .construct "bald_resolve_extract::engine::select::{closure#3}<'7090, '7092, '7093, '7094, '7095, '7096, '7097, '7098, '7099, '7100, '7101, '7102, T>" none []⟩,
     ⟨"_57", .call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::all"
       [(.move "_58" .other), (.move "_63" .other)]⟩]),
   (22, []),
   (23, [⟨"_65", .use (.copy "_34.expressions" .other)⟩,
     ⟨"_66", .construct "bald_resolve_extract::engine::select::{closure#4}<'7268, '7270, '7271, '7272, '7273, '7274, '7275, '7276, '7277, '7278, '7279, '7280, T>" none []⟩,
     ⟨"_64", .call "core::option::{core::option::Option<T>}::is_none_or"
       [(.move "_65" .other), (.move "_66" .other)]⟩]),
   (24, []),
   (25, [⟨"_67", .use (.copy "_11" .bool)⟩]),
   (35, [⟨"_88", .use (.move "_55" .other)⟩,
     ⟨"_87", .call "bald_resolve_extract_types::{bald_resolve_extract_types::Selection}::eager"
       [(.move "_88" .other)]⟩]),
   (36, [⟨"_89", .call "alloc::vec::{alloc::vec::Vec<T>}::new" []⟩]),
   (37, [⟨"_86", .construct "()<bald_resolve_extract_types::Selection, alloc::vec::Vec<usize>>" none
       [(.move "_87" .other), (.move "_89" .other)]⟩]),
   (38, []),
   (39, [⟨"_0", .construct "core::result::Result<(bald_resolve_extract_types::Selection, alloc::vec::Vec<usize>), anyhow::Error>" (some 0)
       [(.move "_86" .other)]⟩]),
   (40, []),
   (1047, []),
   (1048, []),
   (1071, []),
   (1086, []),
   (1087, [])]

def wrapperWrites : Trace :=
  [(0, [⟨"_12", .other "&_7"⟩,
     ⟨"_11", .call "core::option::{core::option::Option<T>}::as_ref"
       [(.move "_12" .other)]⟩]),
   (1, [⟨"_13", .construct "bald_resolve_extract::select_live_inputs::{closure}<'293, '294, '302, '303, '304, '305, '306, '307, '308, '309, '310, '311, '312, T>" none []⟩,
     ⟨"_10", .call "core::option::{core::option::Option<T>}::map_or"
       [(.move "_11" .other), (.int .usize (0)), (.move "_13" .other)]⟩]),
   (2, [⟨"_18", .other "&two-phase-mut _7"⟩,
     ⟨"_17", .call "core::option::{core::option::Option<T>}::as_deref_mut"
       [(.move "_18" .other)]⟩]),
   (3, [⟨"_20", .other "&two-phase-mut _8"⟩,
     ⟨"_19", .call "core::option::{core::option::Option<T>}::as_deref_mut"
       [(.move "_20" .other)]⟩]),
   (4, [⟨"_16", .construct "()<core::option::Option<&'686 mut alloc::vec::Vec<bald_resolve_extract_types::WhyExtract<'687>>>, core::option::Option<&'688 mut core::option::Option<bald_resolve_extract_demand::DemandCatalog>>>" none
       [(.move "_17" .other), (.move "_19" .other)]⟩,
     ⟨"_14", .use (.move "_16.0" .other)⟩,
     ⟨"_15", .use (.move "_16.1" .other)⟩,
     ⟨"_26", .other "&(*_1)"⟩,
     ⟨"_27", .other "&(*_2)"⟩,
     ⟨"_28", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
     ⟨"_29", .use (.copy "_4" .other)⟩,
     ⟨"_30", .use (.copy "_5" .other)⟩,
     ⟨"_31", .use (.copy "_6" .other)⟩,
     ⟨"_32", .use (.move "_14" .other)⟩,
     ⟨"_33", .use (.move "_15" .other)⟩,
     ⟨"_34", .construct "core::option::Option<&'914 [bald_resolve_extract_types::expressions::Provide]>" (some 0) []⟩,
     ⟨"_35", .use (.copy "_9" .other)⟩,
     ⟨"_25", .call "bald_resolve_extract::engine::select"
       [(.move "_26" .other), (.move "_27" .other), (.move "_28" .other), (.move "_29" .other), (.move "_30" .other), (.move "_31" .other), (.move "_32" .other), (.move "_33" .other), (.move "_34" .other), (.move "_35" .other)]⟩]),
   (5, [⟨"_24", .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"
       [(.move "_25" .other)]⟩]),
   (6, []),
   (7, [⟨"_38", .use (.move "(_24 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)⟩,
     ⟨"_23", .use (.move "_38" .other)⟩]),
   (8, [⟨"_21", .use (.move "_23.0" .other)⟩,
     ⟨"_22", .use (.move "_23.1" .other)⟩]),
   (9, []),
   (10, [⟨"_40", .other "&_22"⟩,
     ⟨"_39", .call "alloc::vec::{alloc::vec::Vec<T>}::is_empty"
       [(.move "_40" .other)]⟩]),
   (11, []),
   (12, [⟨"_41", .use (.move "_21" .other)⟩,
     ⟨"_0", .construct "core::result::Result<bald_resolve_extract_types::Selection, anyhow::Error>" (some 0)
       [(.move "_41" .other)]⟩]),
   (13, []),
   (14, []),
   (15, []),
   (37, []),
   (38, [])]

def loadedWrites : Trace :=
  [(0, [⟨"_9", .other "&(*_1)"⟩,
     ⟨"_10", .other "&(*_2)"⟩,
     ⟨"_11", .other "&(*_3) with_metadata(read _3.metadata)"⟩,
     ⟨"_12", .use (.copy "_4" .other)⟩,
     ⟨"_13", .use (.copy "_5" .other)⟩,
     ⟨"_14", .use (.copy "_6" .other)⟩,
     ⟨"_15", .use (.move "_7" .other)⟩,
     ⟨"_16", .construct "core::option::Option<&'352 mut core::option::Option<bald_resolve_extract_demand::DemandCatalog>>" (some 0) []⟩,
     ⟨"_17", .use (.copy "_8" .other)⟩,
     ⟨"_0", .call "bald_resolve_extract::select_live_inputs"
       [(.move "_9" .other), (.move "_10" .other), (.move "_11" .other), (.move "_12" .other), (.move "_13" .other), (.move "_14" .other), (.move "_15" .other), (.move "_16" .other), (.move "_17" .other)]⟩]),
   (1, [])]

theorem predicate_copy : run fn_predicate data_fn_predicate [] = some predicateWrites := by
  decide +kernel

theorem no_expansion : run fn_prepare data_fn_prepare prepareTests = some prepareWrites := by
  decide +kernel

theorem engine_path :
    run fn_engine data_fn_engine (engineTests true true false) = some engineWrites := by
  unfold run
  rw [← pages_exact]
  simp only [← at_block]
  decide +kernel

theorem wrapper_path :
    run fn_wrapper data_fn_wrapper (wrapperTests true) = some wrapperWrites := by
  decide +kernel

theorem loaded_path : run fn_loaded data_fn_loaded [] = some loadedWrites := by
  decide +kernel

/-- A false mask bit must leave this path. With provisional values the
engine must at least consult ld_lld, even if retention eventually does nothing. -/
theorem reject_other_guards :
    run fn_engine data_fn_engine (engineTests false true false) ≠ some engineWrites ∧
    run fn_engine data_fn_engine (engineTests true true true) ≠ some engineWrites := by
  unfold run
  rw [← pages_exact]
  simp only [← at_block]
  decide +kernel

/-- Changing the wrapper to test the selection instead of unneeded must
fail even with the same branch labels. -/
theorem reject_wrong_operand :
    run fn_wrapper (data_fn_wrapper.withRow 10
      [⟨"_40", .other "&_21"⟩,
       ⟨"_39", .call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_40" .other]⟩])
      (wrapperTests true) ≠ some wrapperWrites := by
  decide +kernel

#print axioms predicate_copy
#print axioms no_expansion
#print axioms engine_path
#print axioms wrapper_path
#print axioms loaded_path
#print axioms reject_other_guards
#print axioms reject_wrong_operand
end LinkReference.Equivalence.DriverEagerSelection.Control
