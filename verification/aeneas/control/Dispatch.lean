import Observe
import LinkDispatchMir
import Control_bald_fast_relink
import Control_bald_elf_relink
import Control_bald_elf_driver

open Observe LinkDispatch Aeneas.Control

private def residuals (pcs : List Nat) : List (Site Event) :=
  pcs.map (·, "::from_residual", .failure)

private def someNone (pc : Nat) : Arms Event := (pc, [("Some", .some), ("*", .none)])

open Control_bald_fast_relink in
private def mode : IO Unit := do
  require fn_missing [(0, "ErrorKind::NotFound")]
  require fn_mode [(42, "::kind"), (43, "promoted_const"), (43, "::eq"), (78, "::is_err")]
  -- The is_err test and the discriminant read are of the same Result.
  check "fast mode" fn_mode Mir.mode
    [(32, "Option::None", .decline), (33, "::commit_null", .commitNull),
     (40, "Option::Some", .success), (54, "Option::None", .decline),
     (58, "Option::Some", .failure), (76, "::patch_output_beside", .patch),
     (77, "::and_then", .publishOnOk), (80, "::discard", .discard),
     (94, "::commit_patch", .commitPatch), (100, "Option::Some", .success),
     (114, "Option::None", .decline)]
    [(0, [("Full", .full), ("Null", .nullLink), ("Patch", .patchLink)]),
     result 34 .ok .err, yesNo 44 .missing .other, result 84 .ok .err]
    { choices := [[(79, "true"), (84, "Err")], [(79, "false"), (84, "Ok")]] }
  require fn_publish [(1, "::settle_written")]
  check "publish" fn_publish Mir.publish [(2, "::publish", .publish), (3, "::map", .mapDirty)]

open Control_bald_elf_relink in
private def complete : IO Unit := do
  check "complete" fn_complete Mir.complete
    [(3, "::apply", .lazy), (17, "Option::Some", .success),
     (34, "::discard", .discard), (42, "::recover", .recover), (43, "Option::None", .decline),
     (60, "::run", .replace), (62, "Option::Some", .success),
     (94, "::complete_fast_relink_mode", .mode), (96, "::and_then", .andThen),
     (97, "Option::Some", .propagate), (108, "::recover", .recover), (109, "Option::None", .decline)]
    [(0, [("Some", .hasLazy), ("*", .noLazy)]), result 4 .ok .err,
     (59, [("Some", .hasReplace), ("*", .noReplace)]), result 61 .ok .err, someNone 95]
  check "post" fn_post Mir.post
    ([(32, "::context", .requireMap), (37, "::replay", .replay),
      (79, "Result::Ok", .success)] ++ residuals [43, 59])
    [(31, [("Some", .mapFile), ("*", .noMap)]), branch 34 .ok .err, branch 39 .ok .err]

open Control_bald_elf_driver

private def staged (prior bootstrap : Bool) (expected : List Trace) : IO Unit := do
  -- Both comparisons read the same FastRelinkCheck parameter. The second
  -- switch of each pair tests the boolean assigned by the first.
  let pre := if prior then "PrecreatedPostPool" else "*"
  let boot := if bootstrap then "BootstrapPool" else "*"
  let choice := [(29, pre), (32, bit prior), (93, boot), (96, bit bootstrap)]
  check "two-stage link" fn_staged expected
    ([(35, "::fast_relink", .fast), (52, "_0 = move _54", .propagate),
      (65, "Result::Err", .failure), (97, "::fast_relink", .fast),
      (115, "_0 = move _92", .propagate), (141, "::install", .expand),
      (170, "::apply_expanded_scripts", .scripts), (191, "::append_implied_inputs", .implied),
      (231, "Result::Err", .failure), (262, "::install", .expanded)] ++
      residuals [11, 76, 158, 211, 241, 281, 304, 320, 338])
    [someNone 36, someNone 98] { choices := [choice] }

private def innerSites : List (Site Event) :=
  [(39, "PrecreatedPostPool", .precreated), (40, "BootstrapPool", .bootstrap),
   (41, "::link_full_two_stage", .twoStage), (44, "::fast_relink", .fast),
   (46, "_0 = move _60", .propagate), (74, "AlreadyCompleted", .completed),
   (184, "::install", .singleStage), (189, "::call_mut", .singleStage),
   (191, "::scope", .singleStage)] ++ residuals [109, 147]

private def routeSites : List (Site Overlap.Step) :=
  [(35, "::call_once", .run), (39, "::in_place_scope", .scoped),
   (42, "::validate_debug", .validate), (47, "::from_residual", .overrideError),
   (65, "_0 = move _62", .propagate)]

private def routeArms : List (Arms Overlap.Step) :=
  [yesNo 34 .empty .nonempty, yesNo 41 .err .ok, branch 44 .ok .err]

private def overlap : IO Unit := do
  require fn_expanded [(2, "::overlap_debug"), (5, "const false"),
    (15, "::map"), (27, "::is_empty"), (33, "::is_empty"),
    (35, "::link_expanded::{closure#2}"), (39, "::link_expanded::{closure#3}"),
    (40, "&_62"), (40, "::is_err"), (42, "_37"), (47, "_0 ← ")]
  check "debug collection gate" fn_expanded Overlap.start
    [(5, "::set_overlap_debug", .clear), (8, "::next", .next), (27, "::is_empty", .endInputs)]
    [yesNo 3 .enabled .disabled] {stop := [8, 27]}
  check "debug input" fn_expanded Overlap.input
    [(8, "::next", .next), (16, "::extend", .collect), (27, "::is_empty", .endInputs)]
    [(11, [("Object", .obj), ("*", .other)]), (12, [("Some", .compressed), ("*", .plain)])]
    {entry := 8, stop := [27], iteration := true}
  require fn_expanded [(13, "::deferred_sections")]
  check "debug allocation" fn_expanded Overlap.allocate
    [(31, "::with_arena", .arena), (33, "::is_empty", .inspect)]
    [yesNo 28 .empty .nonempty] {entry := 27, stop := [33]}
  check "debug validation" fn_expanded Overlap.route routeSites routeArms {entry := 33}
  require fn_expandedScope [(1, "::link_expanded::{closure#2}")]
  check "debug scope" fn_expandedScope Overlap.scope
    [(0, "::spawn", .spawn), (1, "::call_once", .run)]
  require fn_expandedSpawn [(1, "const 1")]
  check "debug worker" fn_expandedSpawn Overlap.worker
    [(0, "::iter", .iter), (1, "::with_max_len", .limit), (2, "::for_each", .forEach)]
  check "debug decode" fn_expandedDecode Overlap.decode [(0, "::section_bytes", .decode)]
  require fn_expandedRun [(5, "_4.debug_inputs = move _18"), (5, "_4.write_workers = move _19")]
  check "expanded" fn_expandedRun Mir.expanded
    [(0, "::prepare_link_expanded", .prepare), (5, "::finish_link_expanded", .finish),
     (6, "::map_err", .locate), (15, "::from_residual", .failure)] [branch 2 .ok .err]
  if let some ws := words (← swapped fn_expanded 41) {entry := 33} routeSites routeArms then
    if same ws Overlap.route then throw (IO.userError "missed reversed debug validation")

def main : IO Unit := do
  mode
  complete
  require fn_cached [(0, "::cached")]
  require fn_innerFull [(0, "::link_full")]
  require fn_innerPool [(0, "::call_mut")]
  require fn_fullCall [(2, "::link_expanded")]
  require fn_stagedExpand [(2, "::expand_inputs")]
  require fn_stagedCall [(2, "::link_expanded")]
  check "link" fn_outer Mir.outer
    [(19, "::link_inner", .inner), (20, "::with_kind", .classify), (43, "_0 = move _36", .propagate)]
  check "fast" fn_fast Mir.fast
    [(1, "::call", .cached), (3, "::install", .cached), (7, "::complete", .complete)]
  check "inner" fn_inner Mir.inner innerSites [someNone 45]
  overlap
  check "full" fn_full Mir.full
    ([(30, "::expand_inputs", .expand), (59, "::apply_expanded_scripts", .scripts),
      (69, "::append_implied_inputs", .implied), (82, "::install", .expanded),
      (101, "::call_once", .expanded)] ++ residuals [46, 88, 113, 131, 147, 162])
  require fn_staged [(30, "_40 = const true"), (31, "_40 = const false"),
    (94, "_83 = const true"), (95, "_83 = const false")]
  staged true false Mir.precreated
  staged false true Mir.bootstrap
  staged false false Mir.completed
  if let some ws := words (← swapped fn_inner 45) {} innerSites [someNone 45] then
    if same ws Mir.inner then throw (IO.userError "missed reversed fast result")
  IO.println "Checked 19 dispatch tables against Aeneas."
