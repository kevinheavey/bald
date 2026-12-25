import Observe
import LinkTransactionMir
import Control_bald_native_runtime
import Control_bald_link_outcome
import Control_bald_output_io
import Control_bald_fast_relink_commit
import Control_bald_input_cache_store
import Control_bald_input_cache_format

open Aeneas.Control Observe LinkTransaction

private def verify (name : String) (p : Program) (expected : List Trace)
    (sites : List (Site Event)) (arms : List (Arms Event) := [])
    (r : Region := {}) (reverseEdges : List Nat := []) : IO Unit := do
  check name p expected sites arms r
  for pc in reverseEdges do
    if let some ws := words (← swapped p pc) r sites arms then
      if same ws expected then throw (IO.userError s!"{name} missed swapped successors at {pc}")

private def iteration (pc : Nat) (choices : Choices := []) : Region :=
  { entry := pc, iteration := true, choices := [choices] }

private def errFirst (pc : Nat) (a b : Event) : Arms Event :=
  (pc, [("Err", b), ("*", a)])

private def someFirst (pc : Nat) (a b : Event) : Arms Event :=
  (pc, [("Some", a), ("*", b)])

open Control_bald_native_runtime Control_bald_link_outcome in
private def completion : IO Unit := do
  -- A failed complete_link constructs Err. The success arm forwards
  -- the discriminant returned by commit through map and map_err.
  require fn_runtime [(443, "::map"), (444, "::map_err"), (459, "_645 = core::result::Result::Err"),
    (696, "::write_failure_reports")]
  verify "runtime" fn_runtime Mir.runtime
    [(877, "::from_residual", .earlyError), (427, "::record_cached_dependencies", .dependencies),
     (439, "::complete_link", .complete), (442, "::commit", .commit),
     (646, "::rollback_output_reporting", .rollback), (648, "::disown_failed_commit", .abandon),
     (650, "Result::Err", .failure), (518, "::finish", .finish), (596, "Result::Ok", .success),
     (688, "::rollback_output_reporting", .rollback), (690, "::disown_failed_commit", .abandon),
     (703, "Result::Err", .failure), (764, "Result::Err", .failure)]
    [result 421 .linked .backendError, result 441 .ok .err, result 462 .accepted .refused]
    { choices := [[(441, "Ok")], [(441, "Err"), (462, "Err")]] } [421, 441, 462]
  verify "complete" fn_complete Mir.complete
    ([(0, "::validate_recording", .validate), (5, "::write_side_reports", .reports),
      (24, "::write_dependency_file_for_link", .dependency), (47, "Result::Err", .failure),
      (49, "::publish", .publish), (122, "::notify_parent", .notify), (155, "Result::Ok", .success)] ++
     [30, 72, 130, 171, 190, 205, 219].map (·, "::from_residual", .failure))
    [branch 27 .dependencyOk .dependencyError, branch 52 .ok .err] {} [27, 52]
  verify "rollback" fn_rollback Mir.rollback
    [(0, "::rollback", .rollback), (3, "::report_boundary_error", .report)]
    [errFirst 1 .ok .err] {} [1]
  verify "abandon" fn_abandon Mir.abandon
    [(1, "::fast_relink_committed", .check), (3, "::disown_output_best_effort", .withdraw)]
    [yesNo 2 .fast .cold] {} [2]

open Control_bald_output_io in
private def publication : IO Unit := do
  require fn_extend [(0, "::extend")]
  require fn_regular [(0, "::is_file")]
  require fn_undo [(0, "::roll_back")]
  verify "commit" fn_commit Mir.commit
    [(0, "::publish", .publish), (2, "::new", .retain), (5, "Result::Err", .failure),
     (23, "::take", .clear), (36, "Result::Ok", .success)] [errFirst 1 .ok .err] {} [1]
  verify "publish" fn_publish Mir.publish
    [(7, "Result::Err", .failure), (39, "::with", .install),
     (88, "::from_residual", .failure), (46, "Result::Ok", .success),
     (56, "::with", .saveRetractions), (57, "Result::Ok", .success)]
    [branch 41 .ok .err] {} [41]
  verify "rename" fn_rename Mir.rename
    [(6, "::take", .takeRecords), (18, "Result::Err", .failure),
     (29, "bald_output_stage::publish", .swap), (32, "::unstage", .unstage),
     (42, "::push", .save), (58, "Location::Staged", .restage),
     (61, "Result::Err", .failure), (7, "Result::Ok", .success)]
    [option 5 .item .done, result 33 .ok .err, option 34 .displaced .absent] (iteration 4) [5, 33, 34]
  verify "record" fn_publish Mir.record
    [(62, "::call_once", .record), (63, "::push", .queueRetraction)] []
    (iteration 51 [(52, "Some")])
  verify "retract" fn_phases Mir.retract [(263, "::call_once", .retract)] []
    (iteration 8 [(9, "Some")])
  verify "rollback item" fn_phases Mir.rollbackItem
    [(227, "::remove_tracked_output", .remove), (230, "::push", .report)]
    [errFirst 228 .ok .err] (iteration 19 [(20, "Some"), (187, "false")]) [228]
  verify "phases" fn_phases Mir.phases
    [(1, "::take", .clear), (5, "::rev", .retractReverse), (16, "::rev", .removeReverse),
     (32, "::rev", .restoreReverse), (42, "Result::Ok", .success), (57, "Result::Err", .failure)]
  verify "remove" fn_remove Mir.remove
    [(4, "::remove_if_same_file", .removeWorking), (7, "::entry_identity", .identity),
     (17, "::remove_file", .removeOutput)]
    [(0, [("Staged", .staged), ("*", .visible)]), yesNo 11 .other .same, yesNo 16 .regular .other]
    {} [11, 16]
  verify "restore" fn_phases Mir.restore [(122, "::restore_absent", .restore)]
    [yesNo 73 .unknown .known, yesNo 79 .other .same, yesNo 99 .occupied .statFailed]
    (iteration 35 [(36, "Some")]) [73, 79, 99]

open Control_bald_fast_relink_commit in
private def markers : IO Unit := do
  require fn_openNull [(0, "::prepare_null")]
  require fn_open [(0, "::prepare_patch")]
  verify "null commit" fn_nullCommit Mir.nullCommit
    [(0, "::open", .openCache), (1, "::and_then", .prepareIfOpen), (4, "::touch_modified", .touch),
     (18, "::from_residual", .failure), (10, "::publish", .publish), (34, "::mark_null", .mark),
     (37, "Result::Ok", .success)] [branch 6 .ok .err, someFirst 8 .ready .failed] {} [6, 8]
  verify "null preparation" fn_prepareNull Mir.prepareNull
    [(1, "::write_repair_fields", .repairs), (5, "::is_none_or", .renameIfNeeded),
     (16, "::reseal_notes", .checksum), (23, "::then_some", .test)]
    [(2, [("false", .invalid)]), (6, [("false", .invalid)]),
     (9, [("false", .changed)]), yesNo 12 .unchanged .changed]
  verify "null publication" fn_publishNull Mir.publishNull
    [(1, "::patched_identity", .identity), (3, "::output_identity_patch", .writeMarker),
     (4, "::write_header", .write), (7, "::stat_output", .stat),
     (9, "::output_times_patch", .times), (10, "::write_header", .write)]
    [yesNo 0 .restored .existing] {} [0]
  verify "patch" fn_patch Mir.patch
    [(0, "::mark_fast_relink_committed", .mark), (3, "::open", .openCache),
     (4, "::and_then", .prepareIfOpen), (7, "::settle_output_best_effort", .settle),
     (8, "::seal", .seal)] [someFirst 5 .ready .failed] {} [5]
  -- Early failures set _12 to false. Only a successful prefix can reach
  -- write_code_root and allow the final ready branch.
  require fn_prepare [(29, "_40 = copy _12")]
  verify "prepare" fn_prepare Mir.prepare
    [(2, "::withdraw_identity", .withdraw), (5, "Option::None", .failed),
     (13, "::write_repair_fields", .repairs), (15, "::write_patch_fields", .fields),
     (18, "::is_none_or", .renameIfNeeded), (20, "::reseal_notes", .checksum),
     (22, "::write_code_root", .codeRoot), (28, "_12 = const false", .invalid),
     (35, "Option::None", .failed), (31, "Option::Some", .ready)]
    [yesNo 1 .hasRoot .noRoot, yesNo 3 .ok .err, yesNo 29 .goodFields .badFields]
    { choices := [[(29, "false")], [14, 16, 19, 21, 29].map (·, "true")] } [29]
  verify "seal patch" fn_seal Mir.sealPatch
    [(0, "::patched_identity", .identity), (2, "_0 = const false", .failed),
     (3, "::seal_identity", .writeMarker)] [option 1 .present .absent] {} [1]
  verify "marker" fn_marker Mir.marker
    [(0, "::crash_point", .crashPoint), (1, "::output_identity_patch", .identity),
     (4, "::write_field", .write)]

open Control_bald_input_cache_store Control_bald_input_cache_format in
private def withdraw : IO Unit := do
  require fn_bestEffort [(0, "::disown_output")]
  require fn_writeKey [(2, "::write_all_at")]
  verify "disown" fn_disown Mir.disown
    [(5, "::open_loaded_cache", .openCache), (11, "::withdraw_rename_patch", .renameKey),
     (12, "::withdraw_strict_patch", .strictKey), (13, "::map", .writeBoth),
     (15, "::collect", .collect)]
    [someFirst 4 .loaded .absent, branch 8 .ok .err] {} [4, 8]
  -- Check the order at the eager array map, including both arguments.
  require fn_disown [(11, "_24 ←"), (12, "_25 ←"),
    (13, "_23 = [move _24, move _25]"), (13, "(move _23, move _26)")]
  let [(a, x), (b, y)] := Mir.keys | throw (IO.userError "expected two cache keys")
  require fn_rename [(0, s!"::rename_args_hash_patch(const {x}u64)")]
  require fn_strict [(0, s!"::args_hash_patch(const {y}u64)")]
  let ctor := fun offset len : Nat => s!"::new<{len}usize, {offset}usize>"
  require fn_renameArgs [(1, ctor a 8)]
  require fn_args [(1, ctor b 8)]
  let [identity, times] := Mir.ranges | throw (IO.userError "expected identity and time ranges")
  require fn_identity [(1, ctor identity.1 identity.2)]
  require fn_times [(4, ctor times.1 times.2)]

def main : IO Unit := do
  completion
  publication
  markers
  withdraw
  IO.println "Checked 21 transaction tables and both cache withdrawal keys and write ranges."
