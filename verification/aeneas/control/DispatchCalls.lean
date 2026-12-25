import CallPaths
import LinkDispatchMir
import Control_bald_fast_relink
import Control_bald_elf_relink
import Control_bald_elf_driver

/-!
How a link of ELF files chooses between nothing to do, a patch and a full link, and in which order each publishes, takes back
and records its output. These functions do I/O and start threads, so they do not translate. `CallPaths` finds the calls by name.
-/
namespace DispatchCalls
open CallPaths

open Control_bald_fast_relink Control_bald_elf_relink Control_bald_elf_driver

/-- What the parameter `check` of a link in two stages says, which two tests in a row ask. -/
def asked (one two : String) : List String :=
  let bit := "[const true | const false] = "
  ["check = " ++ one,s!"{bit}{one == "PrecreatedPostPool"}","check = " ++ two,s!"{bit}{two == "BootstrapPool"}"]

def items : List Item := [
  -- An output that cannot get another time gets a full link. A patch is published before the cache records it, and taken back if it failed.
  { called := "complete_fast_relink_mode", program := fn_mode, sets := ["_0"], tests := ["verdict","commit_null"]
    params := names ["par","cache","verdict","output","transaction","mode","diagnostics","stats","timer"], known := ["is_err","and_then"]
    together := [["is_err = true","and_then = Err"],["is_err = false","and_then = Ok"]]
    watch := ["commit_null(","patch_output_beside(","and_then(","discard(","commit_patch("]
    words :=
      let patched := ["patch_output_beside(par, output, verdict.patch.output, transaction, mode, cache_path, closure{cache})",
        "and_then(patch_output_beside, closure{cache, transaction, output, par})"]
      each [[["verdict = Null","commit_null(par, cache, verdict.null)"]],
        [["commit_null = Ok","_0 := Some{Ok{{}}}"],["commit_null = Err","_0 := None{}"]]] ++
      [["verdict = Patch"] ++ patched ++ ["discard(transaction, output)","_0 := None{}"],
        ["verdict = Patch"] ++ patched ++ ["commit_patch(par, cache, verdict.patch)","_0 := Some{Ok{{}}}"],["verdict = Full","_0 := None{}"]] },
  -- The cache learns what this link wrote before others can see it, so that it does not record what another link wrote.
  { called := "publish", program := fn_publish, params := closure, watch := ["resolve(","settle_written(","publish(","map("]
    words := [["resolve(self._1, self._2)","settle_written(self._0, resolve)","publish(self._1, self._3)","map(publish, closure{args.0})"]] },
  -- A refused patch leaves the old output to the full link.
  { called := "complete", program := fn_complete, sets := ["_0"]
    params := names ["par","context","cache","plan","output","map","transaction","diagnostics","stats","timer"]
    tests := ["plan.lazy","apply","plan.replace","run","complete_fast_relink_mode"]
    watch := ["apply(","discard(","recover(","run(","complete_fast_relink_mode(","and_then("]
    words := each [[["plan.lazy = Some","apply(plan.lazy?, par, cache, output, transaction)"]],
        [["apply = Ok","_0 := Some{Ok{{}}}"],["apply = Err","discard(transaction, output)","recover(read#1)","_0 := None{}"]]] ++
      (let run := "run(par, plan.replace?, context, cache, output, transaction, diagnostics, timer)"
      ["plan.lazy = *","plan.replace = Some",run,"run = Ok","_0 := Some{Ok{{}}}"] ::
      each [[["plan.lazy = *"]],[["plan.replace = *"],["plan.replace = Some",run,"run = Err"]],
        [["complete_fast_relink_mode(par, cache, plan.verdict, output, transaction, plan.mode, diagnostics, stats, timer)"]],
        [["complete_fast_relink_mode = *","recover(read#3)","_0 := None{}"],["complete_fast_relink_mode = Some",
          "and_then(complete_fast_relink_mode?, closure{plan.map, plan.endbr, plan.errata, plan.code_session, stats, map, par, context, " ++
            "output, [const true | const false], transaction, cache})","_0 := Some{and_then}"]]]) },
  -- The map, and what a link that changed nothing keeps.
  { called := "complete, afterwards", program := fn_post, params := closure, sets := ["_0"], tests := ["self._5","self._9"]
    watch := ["context(","replay(","preserve_null("]
    words := each [[["self._5 = *"],["self._5 = Some","context(self._0, call_once)",
      "replay(self._6, self._7, {self._8, self._5?}, context?, self._9, self._10)"]],
      [["self._9 = false"],["self._9 = true","preserve_null(self._6, self._11)"]],[["_0 := Ok{{}}"]]] },
  { called := "link", program := fn_link, sets := ["_0"], tests := ["is_ok","fast_relink_committed#1"]
    params := names ["par","input_context","diagnostics","output_transaction","configuration","timer","execution","cache_commit"]
    watch := ["link_inner(","with_kind(","after_link("]
    words := each [[["link_inner(par, Driver{input_context: input_context, diagnostics: diagnostics, output_transaction: output_transaction, " ++
        "execution: execution, cache_commit: cache_commit}, configuration, timer)","with_kind(link_inner, InvalidInput{})"]],
      [["is_ok = false"],["is_ok = true","fast_relink_committed#1 = true"],["is_ok = true","fast_relink_committed#1 = false"],
        ["is_ok = true","fast_relink_committed#1 = false",
          "after_link(input_context, view#2.common.output, view#2.common.map_file?, output_transaction)"]],[["_0 := with_kind"]]] },
  { called := "fast_relink", program := fn_fast, params := names ["par","driver","args","timer","pool"], tests := ["pool"]
    watch := ["install(","call(","complete("]
    words := each [[["pool = Some","install(pool?, closure{driver.input_context, args})"],
        ["pool = None","call(closure{driver.input_context, args}, {par})"]],
      [["complete(par, driver.input_context, driver.cache_commit, [call | install], args.common.output, as_deref, " ++
        "driver.output_transaction, driver.diagnostics, args.common.stats, timer)"]]] },
  { called := "fast_relink, the check", program := fn_cached, params := closure, watch := ["cached("]
    words := [["cached(args.0, self._0, self._1)"]] },
  -- The check comes first, or a link in two stages gets told to make it. After it, that link is told not to.
  { called := "link_inner", program := fn_inner, params := names ["par","driver","configuration","timer"], sets := ["_0"]
    tests := ["[recent_fast_relink | const false]","fast_relink","two_stage_plan#2"], watch := ["link_full_two_stage(","fast_relink(","install(","call_mut(","scope("]
    words :=
      let run := "closure{driver, configuration, timer, unwrap_or_else, compact_wide_arena}"
      each [[["[recent_fast_relink | const false] = true"],["[recent_fast_relink | const false] = false"]],
        [["link_full_two_stage(par, driver, configuration, timer, driver.execution.input_estimate?, two_stage_plan#1?, " ++
          "[PrecreatedPostPool | BootstrapPool])"]]] ++
      each [[["fast_relink(par, driver, view, timer, None{})"]],
        [["fast_relink = Some","_0 := fast_relink?"],["fast_relink = *","two_stage_plan#2 = Some",
            "link_full_two_stage(par, driver, configuration, timer, unwrap_or_else, two_stage_plan#2?, AlreadyCompleted{})"],
          ["fast_relink = *","two_stage_plan#2 = *",s!"install([Some | None]?, {run})"],
          ["fast_relink = *","two_stage_plan#2 = *",s!"call_mut({run}, \{par})"],
          ["fast_relink = *","two_stage_plan#2 = *",s!"scope(par, closure\{{run}})"]]] },
  { called := "link_inner, the link", program := fn_innerRun, params := closure, watch := ["link_full("]
    words := [["link_full(args.0, self._0, self._1, self._2, self._3, self._4)"]] },
  { called := "link_inner, the scope", program := fn_innerScope, params := closure, watch := ["call_mut("]
    words := [["call_mut(self._0, {args.0})"]] },
  { called := "link_full_two_stage", program := fn_staged, sets := ["_0"], tests := ["check","fast_relink#1","fast_relink#2"]
    params := names ["par","driver","configuration","timer","input_estimate","plan","check"], known := ["check","[const true | const false]"]
    together := [asked "PrecreatedPostPool" "*",asked "*" "BootstrapPool",asked "*" "*"]
    watch := ["fast_relink(","install(","apply_expanded_scripts(","append_implied_inputs("]
    words :=
      let built := "[build_route_pool#2? | take_if?]"
      let ready := "[None | call#1? | call#2?]"
      let check (pool : String) := s!"fast_relink(par, driver, view#1, timer, Some\{{pool}})"
      let late := "_0 := Err{format_err#2}"
      ["check = PrecreatedPostPool","_0 := Err{format_err#1}"] ::
      ["check = PrecreatedPostPool",check "[Some | None]?","fast_relink#1 = Some","_0 := fast_relink#1?"] ::
      ["check = *","check = BootstrapPool",check built,"fast_relink#2 = Some","_0 := fast_relink#2?"] ::
      each [[["check = PrecreatedPostPool",check "[Some | None]?","fast_relink#1 = *","check = *"],
          ["check = *","check = BootstrapPool",check built,"fast_relink#2 = *"],["check = *","check = *"]],
        [[s!"install({built}, closure\{compact_wide_arena, driver.input_context, driver.execution.runtime.primed_sizes, view#1, " ++
            "input_estimate.prefer_known_len})",
          s!"apply_expanded_scripts(driver.input_context, configuration, install#1.1?, driver.output_transaction, {ready})",
          "append_implied_inputs(par, driver.input_context, unwrap_or#1, install#1.1?.units)"]],
        [[late],[s!"install(retain_executor, closure\{driver, unwrap_or#1, timer, install#1.1?.units, install#1.1?.input_positions, {ready}, " ++
          "[None{} | plan.write_workers]})"]]] },
  { called := "link_full_two_stage, the inputs", program := fn_stagedExpand, params := closure, watch := ["expand_inputs("]
    words := [["expand_inputs(args.0, self._1, self._3, self._4, closure{self._2, self._3.common})"]] },
  { called := "link_full_two_stage, the link", program := fn_stagedRun, params := closure, watch := ["link_expanded("]
    words := [["link_expanded(args.0, self._0, self._1, self._2, {self._3, self._4}, self._5, self._6)"]] },
  { called := "link_full", program := fn_full, params := names ["par","driver","configuration","timer","input_estimate","compact"]
    watch := ["expand_inputs(","apply_expanded_scripts(","append_implied_inputs(","install(","call_once("]
    words :=
      let ready := "[None | call#1? | call#2?]"
      let run := s!"closure\{driver, unwrap_or, timer, expand_inputs?.units, expand_inputs?.input_positions, {ready}}"
      each [[["expand_inputs(par, driver.input_context, view#1, input_estimate.prefer_known_len, closure{driver.execution.runtime.primed_sizes, " ++
          "view#1.common})",s!"apply_expanded_scripts(driver.input_context, configuration, expand_inputs?, driver.output_transaction, {ready})",
          "append_implied_inputs(par, driver.input_context, unwrap_or, expand_inputs?.units)"]],
        [[s!"install(retain_executor, {run})"],[s!"call_once({run}, \{par})"]]] },
  { called := "link_full, the link", program := fn_fullRun, params := closure, watch := ["link_expanded("]
    words := [["link_expanded(args.0, self._0, self._1, self._2, {self._3, self._4}, self._5, None{})"]] },
  -- Debug data that was left compressed is read beside the link. If the link fails, its own error comes first.
  { called := "link_expanded", program := fn_expanded, sets := ["_0"]
    params := names ["par","driver","args","timer","inputs","layout_prepopulate","write_workers"]
    tests := ["is_empty(new)","is_empty([link_expanded | with_arena])","is_err"]
    watch := ["with_arena(","call_once(","in_place_scope(","validate_debug("]
    words :=
      let late := "[link_expanded | with_arena]"
      let run := "closure{driver.input_context, driver.diagnostics, driver.output_transaction, args, timer, inputs, layout_prepopulate, " ++
        s!"{late}, write_workers, driver}"
      each [[["is_empty(new) = true"],["is_empty(new) = false","with_arena(storage#3, closure{new})"]],
        [[s!"is_empty({late}) = true",s!"call_once({run}, \{par})"],
          [s!"is_empty({late}) = false",s!"in_place_scope(par, closure\{{late}, {run}})","is_err = false","_0 := in_place_scope"],
          [s!"is_empty({late}) = false",s!"in_place_scope(par, closure\{{late}, {run}})","is_err = true",s!"validate_debug({late})",
            "_0 := in_place_scope"]]] },
  { called := "link_expanded, what is late", program := fn_expanded, tests := ["overlap_debug"], upto := some "is_empty"
    params := names ["par","driver","args","timer","inputs"], watch := ["set_overlap_debug("]
    words := [["overlap_debug = false"],["overlap_debug = true","set_overlap_debug(storage#2, const false)"]] },
  { called := "link_expanded, an input", program := fn_expanded, round := some "next", upto := some "is_empty"
    params := names ["par","driver","args","timer","inputs"], tests := ["next","next?","next?.object.decompressed"]
    watch := ["next(","deferred_sections(","extend("]
    words := each [[["next(into_iter#1)"]],[["next = None"],["next = Some","next? = *"],
      ["next = Some","next? = Object","next?.object.decompressed = *"],["next = Some","next? = Object","next?.object.decompressed = Some","deferred_sections(next?.object.decompressed?)","extend(new, map)"]]] },
  { called := "link_expanded, the link", program := fn_run, params := closure, sets := ["debug_inputs","write_workers"]
    watch := ["prepare_link_expanded(","finish_link_expanded(","map_err("]
    words := [["prepare_link_expanded(args.0, self._0, self._1, self._2, self._3, self._4, self._5, self._6)","debug_inputs := self._7",
      "write_workers := self._8","finish_link_expanded(args.0, self._0, self._1, self._2, self._3, self._4, " ++
        "self._9.execution.layout_tuning, prepare_link_expanded?)","map_err(finish_link_expanded, closure{self._0, self._3})"]] },
  { called := "link_expanded, the scope", program := fn_scope, params := closure, watch := ["spawn(","call_once("]
    words := [["spawn(args.1, closure{self._0})","call_once(self._1, {args.0})"]] },
  { called := "link_expanded, the worker", program := fn_worker, params := closure, watch := ["iter(","with_max_len(","for_each("]
    words := [["iter(args.0, self._0)","with_max_len(iter, const 1usize)","for_each(with_max_len, closure{})"]] },
  { called := "link_expanded, a section", program := fn_decode, params := closure, watch := ["section_bytes("]
    words := [["section_bytes(args.0.0, args.0.1)"]] }]

open LinkDispatch in
/-- How the tables of `LinkDispatch` call what the views show, by how an event starts. A word that does not start like `only` is not
of that table. The tables also have the errors that `?` returns, which no view shows. -/
def models : List (String × String × List (String × List Event) × List Trace) := [
  ("complete_fast_relink_mode","",[("verdict = Null",[.nullLink]),("verdict = Patch",[.patchLink]),("verdict = Full",[.full]),
    ("commit_null(",[.commitNull]),("commit_null = Ok",[.ok]),("commit_null = Err",[.err]),
    ("patch_output_beside(",[.patch]),("and_then(",[.publishOnOk]),("discard(",[.discard,.err]),("commit_patch(",[.ok,.commitPatch]),
    ("_0 := None",[.decline]),("_0 := Some{Ok",[.success]),("_0 := Some{Err",[.failure])],Mir.mode),
  ("publish","",[("publish(",[.publish]),("map(",[.mapDirty])],Mir.publish),
  ("complete","",[("plan.lazy = Some",[.hasLazy]),("plan.lazy = *",[.noLazy]),("apply(",[.lazy]),("apply = Ok",[.ok]),("apply = Err",[.err]),
    ("plan.replace = Some",[.hasReplace]),("plan.replace = *",[.noReplace]),("run(",[.replace]),("run = Ok",[.ok]),("run = Err",[.err]),
    ("discard(",[.discard]),("recover(",[.recover]),("complete_fast_relink_mode(",[.mode]),("complete_fast_relink_mode = *",[.none]),
    ("complete_fast_relink_mode = Some",[.some]),("and_then(",[.andThen]),("_0 := None",[.decline]),("_0 := Some{Ok",[.success]),
    ("_0 := Some{and_then",[.propagate])],Mir.complete),
  ("complete, afterwards","",[("self._5 = *",[.noMap]),("self._5 = Some",[.mapFile]),("context(",[.requireMap,.ok]),("replay(",[.replay,.ok]),
    ("_0 := Ok",[.success])],Mir.post),
  ("link","",[("link_inner(",[.inner]),("with_kind(",[.classify]),("_0 := with_kind",[.propagate])],Mir.outer),
  ("fast_relink","",[("install(",[.cached]),("call(",[.cached]),("complete(",[.complete])],Mir.fast),
  ("link_inner","",[("[recent_fast_relink | const false] = true",[.precreated,.twoStage]),
    ("[recent_fast_relink | const false] = false",[.bootstrap,.twoStage]),("fast_relink(",[.fast]),("fast_relink = Some",[.some]),
    ("fast_relink = *",[.none]),("two_stage_plan#2 = Some",[.completed]),("two_stage_plan#2 = *",[.singleStage]),
    ("_0 := fast_relink",[.propagate])],Mir.inner)] ++
  (let stages : List (String × List Event) := [("fast_relink(",[.fast]),("fast_relink#1 = Some",[.some]),("fast_relink#1 = *",[.none]),
    ("fast_relink#2 = Some",[.some]),("fast_relink#2 = *",[.none]),("install([",[.expand]),("install(retain",[.expanded]),("expand_inputs(",[.expand]),
    ("apply_expanded_scripts(",[.scripts]),("append_implied_inputs(",[.implied]),("_0 := Err",[.failure]),("_0 := fast_relink",[.propagate]),
    ("call_once(",[.expanded])]
  [("link_full_two_stage","check = PrecreatedPostPool",stages,Mir.precreated),
    ("link_full_two_stage","check = * check = BootstrapPool",stages,Mir.bootstrap),
    ("link_full_two_stage","check = * check = *",stages,Mir.completed),("link_full","",stages,Mir.full)]) ++
  [("link_expanded, the link","",[("prepare_link_expanded(",[.prepare,.ok]),("finish_link_expanded(",[.finish]),("map_err(",[.locate])],Mir.expanded)]

open LinkDispatch in
/-- The same for the debug data that is read beside the link. -/
def beside : List (String × String × List (String × List Overlap.Step) × List Overlap.Row) := [
  ("link_expanded, what is late","",[("overlap_debug = true",[.enabled]),("overlap_debug = false",[.disabled,.endInputs]),
    ("set_overlap_debug(",[.clear,.next])],Overlap.start),
  ("link_expanded, an input","",[("next(",[.next]),("next = None",[.endInputs]),("next? = *",[.other]),("next? = Object",[.obj]),
    ("next?.object.decompressed = *",[.plain]),("next?.object.decompressed = Some",[.compressed]),("extend(",[.collect])],Overlap.input),
  ("link_expanded","",[("is_empty(new) = true",[.empty,.inspect]),("is_empty(new) = false",[.nonempty]),("with_arena(",[.arena,.inspect])],
    Overlap.allocate),
  ("link_expanded","",[("is_empty([link_expanded | with_arena]) = true",[.empty]),("is_empty([link_expanded | with_arena]) = false",[.nonempty]),
    ("call_once(",[.run]),("in_place_scope(",[.scoped]),("is_err = false",[.ok]),("is_err = true",[.err]),("validate_debug(",[.validate,.ok]),
    ("_0 := in_place_scope",[.propagate])],Overlap.route),
  ("link_expanded, the scope","",[("spawn(",[.spawn]),("call_once(",[.run])],Overlap.scope),
  ("link_expanded, the worker","",[("iter(",[.iter]),("with_max_len(",[.limit]),("for_each(",[.forEach])],Overlap.worker),
  ("link_expanded, a section","",[("section_bytes(",[.decode])],Overlap.decode)]

/-- The views and the tables of a model have the same paths, but for those that `early` leaves out. -/
def modelled {E : Type} [DecidableEq E] [Repr E] (models : List (String × String × List (String × List E) × List (List E)))
    (early : String → List E → Bool) : IO Unit := do
  for (called,only,events,table) in models do
    let some i := items.find? (·.called == called) | throw (IO.userError s!"no function {called}")
    let words := (i.words.filter fun w => (" ".intercalate w).startsWith only).map fun w =>
      w.flatMap fun e => ((events.find? fun (start,_) => e.startsWith start).map (·.2)).getD []
    unless Observe.same (words.filter (!early called ·)) (table.filter (!early called ·)) do
      throw (IO.userError s!"{called} {only}: LinkDispatch expects other paths than {repr words}")

/-- Tests whose outcomes are exchanged, to see that the check then fails. -/
def faults : List (String × String) := [("complete_fast_relink_mode","commit_null"),("complete_fast_relink_mode","is_err"),
  ("complete","plan.lazy"),("complete","run"),("link","fast_relink_committed#1"),("link_inner","fast_relink"),
  ("link_full_two_stage","fast_relink#1"),("link_full_two_stage","fast_relink#2"),("link_expanded","is_err")]

/-- Calls into the crates of the link that no view shows. They choose a pool or a layout policy, or set how a file is read. -/
def aside : List String := ["deref","call","reuse_in_place_only_when_unused","transcoded","two_stage_plan","recent_fast_relink","configure_parse",
  "transcoded_workers"]

end DispatchCalls

def main : IO Unit := do
  DispatchCalls.modelled DispatchCalls.models fun called t => called != "complete_fast_relink_mode" && t.getLast? == some .failure
  DispatchCalls.modelled DispatchCalls.beside fun _ t => t.getLast? == some .overrideError
  CallPaths.run "the choice of the kind of link" DispatchCalls.items DispatchCalls.faults
    ["bald_elf_driver","bald_fast_relink","bald_elf_relink","bald_elf_replace","bald_output_patch","bald_output_io","bald_input_cache_commit"] DispatchCalls.aside
