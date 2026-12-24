-- Independent labels for the rustc 1.100 MIR replay. No successors are supplied.
import LinkTransactionMir

namespace LinkTransaction

structure Region where
  crate : String
  name : String
  receiver : Option String
  sites : List (Nat × String × Event)
  arms : List (Nat × String × Event)
  choices : List (List (Nat × String))
  start : Nat
  stop : List Nat
  iteration : Bool
  table : List Trace

def runtimeRegion : Region :=
  ⟨"native-runtime", "run::{closure#17}", none,
   [(208, "::from_residual(", .earlyError),
    (326, "::record_cached_dependencies(", .dependencies),
    (336, " = complete_link(", .complete),
    (340, "OutputTransaction::commit(", .commit),
    (345, " = rollback_output_reporting(", .rollback),
    (348, " = disown_failed_commit(", .abandon),
    (350, "::Err(move _557)", .failure),
    (380, "::finish::", .finish),
    (418, "::Ok(move _738)", .success),
    (419, " = rollback_output_reporting(", .rollback),
    (421, " = disown_failed_commit(", .abandon),
    (434, "::Err(move _704)", .failure),
    (454, "::Err(move _736)", .failure)],
   [(319, "0", .linked),
    (319, "1", .backendError),
    (338, "0", .ok),
    (338, "1", .err),
    (344, "0", .accepted),
    (344, "1", .refused)],
   [[(338, "0"), (344, "0")], [(338, "0"), (344, "1")], [(338, "1"), (344, "1")]], 0, [], false, Mir.runtime⟩

def completeRegion : Region :=
  ⟨"link-outcome", "complete_link", none,
   [(0, "validate_recording(", .validate),
    (5, "write_side_reports(", .reports),
    (24, "write_dependency_file_for_link(", .dependency),
    (31, "::Err(", .failure),
    (32, "OutputTransaction::publish(", .publish),
    (83, "notify_parent(", .notify),
    (92, "::Ok(", .success),
    (6, "::from_residual(", .failure),
    (11, "::from_residual(", .failure),
    (28, "::from_residual(", .failure),
    (37, "::from_residual(", .failure),
    (44, "::from_residual(", .failure),
    (52, "::from_residual(", .failure),
    (89, "::from_residual(", .failure)],
   [(27, "0", .dependencyOk),
    (27, "1", .dependencyError),
    (35, "0", .ok),
    (35, "1", .err)],
   [[]], 0, [], false, Mir.complete⟩

def commitRegion : Region :=
  ⟨"output-io", "commit", some "_1: OutputTransaction",
   [(0, "OutputTransaction::publish(", .publish),
    (2, "Box::<OutputTransaction>::new(", .retain),
    (3, "::Err(", .failure),
    (5, "take::<TransactionState>", .clear),
    (12, "::Ok(", .success)],
   [(1, "0", .ok),
    (1, "1", .err)],
   [[]], 0, [], false, Mir.commit⟩

def publishRegion : Region :=
  ⟨"output-io", "publish", some "_1: &OutputTransaction",
   [(15, "::Err(", .failure),
    (16, "::with::<Result", .install),
    (20, "::from_residual(", .failure),
    (22, "::Ok(", .success),
    (33, "::with::<()", .saveRetractions),
    (34, "::Ok(", .success)],
   [(18, "0", .ok),
    (18, "1", .err)],
   [[]], 0, [], false, Mir.publish⟩

def renameRegion : Region :=
  ⟨"output-io", "publish::{closure#2}", some "",
   [(8, "::take::<Vec", .takeRecords),
    (17, "::Err(", .failure),
    (22, " = publish(", .swap),
    (25, "::unstage(", .unstage),
    (33, "Vec::<DisplacedOutput>::push", .save),
    (28, "Location::Staged", .restage),
    (35, "::Err(", .failure),
    (39, "::Ok(", .success)],
   [(5, "0", .done),
    (5, "1", .item),
    (26, "0", .ok),
    (26, "1", .err),
    (27, "1", .displaced),
    (27, "0", .absent)],
   [[]], 4, [], true, Mir.rename⟩

def recordRegion : Region :=
  ⟨"output-io", "publish", some "_1: &OutputTransaction",
   [(29, "::call_once(", .record),
    (31, "::push(", .queueRetraction)],
   [],
   [[(28, "1")]], 27, [], true, Mir.record⟩

def retractRegion : Region :=
  ⟨"output-io", "roll_back", some "_1: &mut OutputTransaction",
   [(11, "::call_once(", .retract)],
   [],
   [[(9, "1")]], 8, [], true, Mir.retract⟩

def rollbackItemRegion : Region :=
  ⟨"output-io", "roll_back", some "_1: &mut OutputTransaction",
   [(43, "remove_tracked_output(", .remove),
    (46, "::push(", .report)],
   [(44, "0", .ok),
    (44, "1", .err)],
   [[(20, "1"), (23, "0")]], 19, [], true, Mir.rollbackItem⟩

def rollbackRegion : Region :=
  ⟨"link-outcome", "rollback_output_reporting", none,
   [(0, "OutputTransaction::rollback(", .rollback),
    (3, "report_boundary_error", .report)],
   [(1, "0", .ok),
    (1, "1", .err)],
   [[]], 0, [], false, Mir.rollback⟩

def phasesRegion : Region :=
  ⟨"output-io", "roll_back", some "_1: &mut OutputTransaction",
   [(1, "take::<TransactionState>", .clear),
    (5, "::rev(", .retractReverse),
    (16, "::rev(", .removeReverse),
    (57, "::rev(", .restoreReverse),
    (116, "::Ok(", .success),
    (125, "::Err(", .failure)],
   [],
   [[]], 0, [], false, Mir.phases⟩

def removeRegion : Region :=
  ⟨"output-io", "remove_tracked_output", none,
   [(4, "remove_if_same_file(", .removeWorking),
    (7, "entry_identity(", .identity),
    (22, "remove_file::<", .removeOutput)],
   [(0, "1", .staged),
    (0, "otherwise", .visible),
    (17, "0", .same),
    (17, "otherwise", .other),
    (21, "0", .other),
    (21, "otherwise", .regular)],
   [[]], 0, [], false, Mir.remove⟩

def restoreRegion : Region :=
  ⟨"output-io", "roll_back", some "_1: &mut OutputTransaction",
   [(98, "restore_absent(", .restore)],
   [(64, "0", .known),
    (64, "otherwise", .unknown),
    (69, "0", .same),
    (69, "otherwise", .other),
    (83, "0", .statFailed),
    (83, "otherwise", .occupied)],
   [[(61, "1")]], 60, [], true, Mir.restore⟩

def nullCommitRegion : Region :=
  ⟨"fast-relink-commit", "commit_null", none,
   [(0, "::open(", .openCache),
    (1, "::and_then", .prepareIfOpen),
    (4, "touch_modified(", .touch),
    (9, "::from_residual(", .failure),
    (12, "::publish(", .publish),
    (16, "::mark_null(", .mark),
    (17, "::Ok(", .success)],
   [(6, "0", .ok),
    (6, "1", .err),
    (8, "0", .failed),
    (8, "1", .ready)],
   [[]], 0, [], false, Mir.nullCommit⟩

def prepareNullRegion : Region :=
  ⟨"fast-relink-commit", "prepare_null", some "_1: Transaction",
   [(1, "write_repair_fields", .repairs),
    (5, "::is_none_or", .renameIfNeeded),
    (15, "::reseal_notes", .checksum),
    (16, "::then_some", .test)],
   [(2, "0", .invalid),
    (6, "0", .invalid),
    (10, "0", .changed),
    (13, "0", .changed),
    (13, "otherwise", .unchanged)],
   [[]], 0, [], false, Mir.prepareNull⟩

def publishNullRegion : Region :=
  ⟨"fast-relink-commit", "publish", some "_1: PreparedNull",
   [(1, "patched_identity(", .identity),
    (3, "::output_identity_patch(", .writeMarker),
    (4, "::write_header::<80>", .write),
    (5, "stat_output(", .stat),
    (7, "::output_times_patch(", .times),
    (8, "::write_header::<16>", .write)],
   [(0, "0", .existing),
    (0, "otherwise", .restored)],
   [[]], 0, [], false, Mir.publishNull⟩

def patchRegion : Region :=
  ⟨"fast-relink-commit", "commit_patch", none,
   [(0, "mark_fast_relink_committed(", .mark),
    (3, "::open(", .openCache),
    (4, "::and_then", .prepareIfOpen),
    (6, "settle_output_best_effort(", .settle),
    (7, "::seal(", .seal)],
   [(5, "0", .failed),
    (5, "1", .ready)],
   [[]], 0, [], false, Mir.patch⟩

def prepareRegion : Region :=
  ⟨"fast-relink-commit", "prepare_patch", some "_1: Transaction",
   [(2, "::withdraw_identity(", .withdraw),
    (4, "::None", .failed),
    (9, "write_repair_fields", .repairs),
    (11, "write_patch_fields", .fields),
    (14, "::is_none_or", .renameIfNeeded),
    (16, "::reseal_notes", .checksum),
    (18, "write_code_root", .codeRoot),
    (19, "_12 = const false", .invalid),
    (21, "::None", .failed),
    (22, "::Some(", .ready)],
   [(1, "0", .noRoot),
    (1, "otherwise", .hasRoot),
    (3, "0", .err),
    (3, "otherwise", .ok),
    (20, "0", .badFields),
    (20, "otherwise", .goodFields)],
   [[(20, "0")], [(10, "otherwise"), (12, "otherwise"), (15, "otherwise"), (17, "otherwise"), (20, "otherwise")]], 0, [], false, Mir.prepare⟩

def sealPatchRegion : Region :=
  ⟨"fast-relink-commit", "seal", some "_1: ReadyToSeal",
   [(0, "patched_identity(", .identity),
    (3, "_0 = const false", .failed),
    (4, "::seal_identity(", .writeMarker)],
   [(1, "0", .absent),
    (1, "1", .present)],
   [[]], 0, [], false, Mir.sealPatch⟩

def markerRegion : Region :=
  ⟨"fast-relink-commit", "seal_identity", some "_1: ReadyToSeal",
   [(0, "crash_point(", .crashPoint),
    (1, "output_identity_patch(", .identity),
    (4, "::write_field(", .write)],
   [],
   [[]], 0, [], false, Mir.marker⟩

def abandonRegion : Region :=
  ⟨"link-outcome", "disown_failed_commit", none,
   [(1, "fast_relink_committed(", .check),
    (3, "disown_output_best_effort(", .withdraw)],
   [(2, "0", .cold),
    (2, "otherwise", .fast)],
   [[]], 0, [], false, Mir.abandon⟩

def disownRegion : Region :=
  ⟨"input-cache-store", "disown_output", none,
   [(5, "open_loaded_cache(", .openCache),
    (11, "::withdraw_rename_patch(", .renameKey),
    (13, "::withdraw_strict_patch(", .strictKey),
    (14, "::map::<", .writeBoth),
    (16, "::collect::<", .collect)],
   [(4, "0", .absent),
    (4, "1", .loaded),
    (9, "0", .ok),
    (9, "1", .err)],
   [[]], 0, [], false, Mir.disown⟩

def regions : List Region :=
  [runtimeRegion,
   completeRegion,
   commitRegion,
   publishRegion,
   renameRegion,
   recordRegion,
   retractRegion,
   rollbackItemRegion,
   rollbackRegion,
   phasesRegion,
   removeRegion,
   restoreRegion,
   nullCommitRegion,
   prepareNullRegion,
   publishNullRegion,
   patchRegion,
   prepareRegion,
   sealPatchRegion,
   markerRegion,
   abandonRegion,
   disownRegion]

end LinkTransaction
