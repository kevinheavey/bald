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
  check "publish" fn_publish Mir.publish [(0, "::publish", .publish), (1, "::map", .mapDirty)]

open Control_bald_elf_relink in
private def complete : IO Unit := do
  check "complete" fn_complete Mir.complete
    [(3, "::apply", .lazy), (17, "Option::Some", .success),
     (34, "::discard", .discard), (42, "::recover", .recover), (43, "Option::None", .decline),
     (60, "::run", .replace), (62, "Option::Some", .success),
     (87, "::complete_fast_relink_mode", .mode), (89, "::and_then", .andThen),
     (90, "Option::Some", .propagate), (101, "::recover", .recover), (102, "Option::None", .decline)]
    [(0, [("Some", .hasLazy), ("*", .noLazy)]), result 4 .ok .err,
     (59, [("Some", .hasReplace), ("*", .noReplace)]), result 61 .ok .err, someNone 88]
  check "post" fn_post Mir.post
    ([(34, "::context", .requireMap), (37, "::replay", .replay),
      (72, "Result::Ok", .success)] ++ residuals [43, 54])
    [(31, [("Some", .mapFile), ("*", .noMap)]), branch 36 .ok .err, branch 39 .ok .err]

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
  [(35, "PrecreatedPostPool", .precreated), (36, "BootstrapPool", .bootstrap),
   (37, "::link_full_two_stage", .twoStage), (40, "::fast_relink", .fast),
   (42, "_0 = move _57", .propagate), (70, "AlreadyCompleted", .completed),
   (180, "::install", .singleStage), (185, "::call_mut", .singleStage),
   (187, "::scope", .singleStage)] ++ residuals [105, 143]

private def expanded : IO Unit := do
  let sites : List (Site Event) :=
    [(35, "::call_once", .invoke), (39, "::in_place_scope", .debugScope),
     (42, "::validate_debug", .validateDebug), (47, "::from_residual", .failure),
     (65, "_0 = move _62", .propagate)]
  let arms := [yesNo 34 Event.direct .overlap, yesNo 41 .err .ok, branch 44 .ok .err]
  -- Both the direct and the scoped call enter the same FnOnce body.
  require fn_expanded [(33, "::is_empty"), (35, "link_expanded::{closure#2}"),
    (39, "link_expanded::{closure#3}"), (40, "::is_err")]
  require fn_expandedScope [(1, "link_expanded::{closure#2}")]
  check "expanded entry" fn_expanded Mir.expandedEntry sites arms
  check "expanded scope" fn_expandedScope Mir.expandedScope
    [(0, "::spawn", .spawn), (1, "::call_once", .invoke)]
  check "expanded run" fn_expandedRun Mir.expanded
    [(0, "::prepare_link_expanded", .prepare), (5, "::finish_link_expanded", .finish),
     (12, "::from_residual", .failure)] [branch 2 .ok .err]
  for pc in [34, 41, 44] do
    let some ws := words (← swapped fn_expanded pc) {} sites arms
      | throw (IO.userError s!"incomplete search after swapping expanded branch at {pc}")
    if same ws Mir.expandedEntry then throw (IO.userError s!"missed reversed expanded branch at {pc}")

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
    [(19, "::link_inner", .inner), (20, "::with_kind", .classify), (40, "_0 = move _36", .propagate)]
  check "fast" fn_fast Mir.fast
    [(1, "::call", .cached), (3, "::install", .cached), (7, "::complete", .complete)]
  check "inner" fn_inner Mir.inner innerSites [someNone 41]
  expanded
  check "full" fn_full Mir.full
    ([(25, "::expand_inputs", .expand), (54, "::apply_expanded_scripts", .scripts),
      (64, "::append_implied_inputs", .implied), (77, "::install", .expanded),
      (96, "::call_once", .expanded)] ++ residuals [41, 83, 108, 126, 142, 157])
  require fn_staged [(30, "_40 = const true"), (31, "_40 = const false"),
    (94, "_83 = const true"), (95, "_83 = const false")]
  staged true false Mir.precreated
  staged false true Mir.bootstrap
  staged false false Mir.completed
  if let some ws := words (← swapped fn_inner 41) {} innerSites [someNone 41] then
    if same ws Mir.inner then throw (IO.userError "missed reversed fast result")
  IO.println "Checked 14 dispatch tables against Aeneas."
