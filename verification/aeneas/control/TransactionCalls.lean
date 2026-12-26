import CallPaths
import LinkTransactionMir
import LinkRollbackMir
import LinkMappedMir
import Control_bald_native_runtime
import Control_bald_link_outcome
import Control_bald_output_io
import Control_bald_output_stage
import Control_bald_fast_relink_commit
import Control_bald_input_cache_store
import Control_bald_input_cache_format
import Control_bald_elf_replace_again

/-!
In which order a link publishes its output and records it, and how it takes both back. These functions do I/O and run callbacks,
so they do not translate. `CallPaths` finds the calls by name.
-/
namespace TransactionCalls
open CallPaths

namespace Link
open Control_bald_native_runtime Control_bald_link_outcome

/-- What a failed link does: it takes back its files, and withdraws what a patch may have told the cache. -/
def withdrawn (transaction error : String) : List String :=
  [s!"rollback_output_reporting(self._35, {transaction})","disown_failed_commit",s!"_0 := Err\{{error}}"]

def items : List Item := [
  -- Only outputs that the transaction has committed reach the cache (`finish`).
  { called := "run, after the link", program := fn_runtime, params := closure, sets := ["_0"]
    tests := ["[call_mut | install]","complete_link","[map_err | Err]"], known := ["complete_link","[map_err | Err]"]
    together := [["complete_link = Ok","[map_err | Err] = Ok"],["complete_link = Ok","[map_err | Err] = Err"],
      ["complete_link = Err","[map_err | Err] = Err"]]
    watch := ["record_cached_dependencies()","complete_link()","commit(transaction#1","rollback_output_reporting(","disown_failed_commit()","finish()"]
    words :=
      let refused := "[map_err | Err] = Err" :: withdrawn "[map_err | Err].err.1" "into#1"
      each [[["[call_mut | install] = Ok"]],[[],["record_cached_dependencies"]],[["complete_link"]],
        [["complete_link = Ok","commit(transaction#1, self._28)","[map_err | Err] = Ok","finish","_0 := Ok{default#4}"],
          ["complete_link = Ok","commit(transaction#1, self._28)"] ++ refused,"complete_link = Err" :: refused]] ++
      -- A failed link writes its reports in a transaction of their own.
      each [[["[call_mut | install] = Err"]],[withdrawn "transaction#1" "into#3",withdrawn "transaction#1" "into#2",
        ["rollback_output_reporting(self._35, transaction#1)","disown_failed_commit","rollback_output_reporting(self._35, transaction#2)",
          "_0 := Err{into#3}"]]] },
  { called := "complete_link", program := fn_complete, sets := ["_0"], tests := ["warnings_block_output"]
    params := names ["par","cache","diagnostics","transaction","args","output","command","dependencies","samples","done","redirect","elf_input"]
    watch := ["validate_recording(","write_side_reports()","write_dependency_file_for_link()","publish(","notify_parent("]
    words := each [[["validate_recording(cache)","write_side_reports"]],[[],["write_dependency_file_for_link"]],
      ["warnings_block_output = true","_0 := Err{fatal_warnings#2}"] ::
      each [[["warnings_block_output = false","publish(transaction, par)"]],[[],["notify_parent(done?)"]],
        [["_0 := Ok{[map#2 | published | None]}"]]]] },
  { called := "rollback_output_reporting", program := fn_rollback, params := names ["color","transaction"], tests := ["rollback"]
    watch := ["rollback(","report_boundary_error("]
    words := [["rollback(transaction)","rollback = *"],
      ["rollback(transaction)","rollback = Err","report_boundary_error(color, Environment{}, context)"]] },
  { called := "disown_failed_commit", program := fn_abandon, params := names ["cache"], tests := ["fast_relink_committed"]
    watch := ["fast_relink_committed(","disown_output_best_effort("]
    words := [["fast_relink_committed(read)","fast_relink_committed = false"],
      ["fast_relink_committed(read)","fast_relink_committed = true","disown_output_best_effort(cache)"]] }]
end Link

namespace Output
open Control_bald_output_io Control_bald_output_stage

def check := "call(self.artifact_check?, {par, next#1?, const true})"
def record := ["call_once(next#2?.0, {par})","push(with_capacity, next#2?.1)"]

def items : List Item := [
  { called := "publish", program := Control_bald_output_io.fn_publish, params := names ["self","par"], sets := ["_0"]
    tests := ["None{}","is_empty(with#3?)"], watch := ["with(self.state, closure{self})","with(self.state, closure{with_capacity})"]
    words := ["None{} = Some","_0 := Err{None{}?}"] :: each [[[],["None{} = *"]],[["with(self.state, closure{self})"]],
      [["is_empty(with#3?) = true"],["is_empty(with#3?) = false","with(self.state, closure{with_capacity})"]],[["_0 := Ok{{}}"]]] },
  { called := "publish, the check of an output", program := Control_bald_output_io.fn_publish, params := names ["self","par"]
    round := some "call", tests := ["call"], upto := some "branch", watch := ["call(","with(self.state, closure{next#1?})","get_or_insert("]
    words := [[check,"call = *"],[check,"call = Err","with(self.state, closure{next#1?})","get_or_insert(None{}, call.err)"]] },
  -- What is recorded after the files are in place can be withdrawn.
  { called := "publish, a record", program := Control_bald_output_io.fn_publish, params := names ["self","par"]
    round := some "call_once", watch := ["call_once(","push(","with("]
    words := [record,record ++ ["with(self.state, closure{with_capacity})"]] },
  { called := "publish, the retractions", program := fn_extend, params := closure, watch := ["extend("]
    words := [["extend(args.0.published, self._0)"]] },
  -- Views of written files go once all outputs are in place, before a build is told of them.
  { called := "publish, an output", program := fn_rename, params := closure, round := some "next", sets := ["_0","location"]
    tests := ["next","eq","publish#2","map_err","map_err.ok"], watch := ["publish(","unstage(","push(","take("]
    words := [["next = None","publish(args.0.mappings)","take(args.0.after_publish)","_0 := Ok{take}"],["next = Some","eq = true","_0 := Err{msg}"]] ++
      each [[["next = Some","eq = false","publish(next?.location)"]],["publish#2 = *"] ::
        each [[["publish#2 = Some","publish(publish#2?, next?.path)","unstage(self._0.staging, next?.path)"]],
          [["map_err = Ok","map_err.ok = None"],["map_err = Ok","map_err.ok = Some",
              "push(args.0.displaced, DisplacedOutput{original: clone, aside: map_err.ok?, identity: ok})"],
            ["map_err = Err","location := Staged{working: publish#2?}","_0 := Err{map_err.err}"]]]] },
  { called := "commit", program := fn_commit, params := names ["self","par"], sets := ["_0"], tests := ["publish"]
    watch := ["publish(","new(","take("]
    words := [["publish(self, par)","publish = Err","new(self)","_0 := Err{CommitFailure{error: publish.err, transaction: new}}"],
      ["publish(self, par)","publish = *","take(get_mut)","take(take#1.mappings)","take(self.staging)",
        "_0 := Ok{CommittedOutputs{displaced: take#1.displaced, take#3}}"]] },
  { called := "rollback", program := fn_undo, params := names ["self"], watch := ["roll_back("], words := [["roll_back(self)"]] },
  -- The last record goes first, then the new files, then the old ones come back.
  { called := "roll_back", program := fn_phases, params := names ["self"], sets := ["_0"], watch := ["take(","rev("]
    words := each [[["take(get_mut)","rev(into_iter#1)","rev(into_iter#3)","rev(into_iter#6)"]],[["_0 := Ok{{}}"],["_0 := Err{msg}"]]] },
  { called := "roll_back, a record", program := fn_phases, params := names ["self"], round := some "call_once", upto := some "new"
    watch := ["call_once("], words := [["call_once(next#1?, {})"]] },
  { called := "roll_back, an output", program := fn_phases, params := names ["self"], round := some "eq", upto := some "into_iter(new#2"
    tests := ["eq","remove_tracked_output","next#2?.location","publish"], watch := ["publish(","extend(","retain(","remove_tracked_output(","push("]
    words :=
      -- A report of what went wrong stays, even if the link did not finish it.
      let kept := "retain(take.displaced, closure{next#2?.path, new#2})"
      let staged := ["eq = true","next#2?.location = Staged","publish(next#2?.location.staged.working, next#2?.path)"]
      [["eq = true","next#2?.location = *",kept],staged ++ ["publish = Ok","extend(new#2, publish.ok)",kept],
        staged ++ ["publish = Err","push(new#1, must_use#5)",kept],
        ["eq = false","remove_tracked_output(self.staging, next#2?)","remove_tracked_output = *"],
        ["eq = false","remove_tracked_output(self.staging, next#2?)","remove_tracked_output = Err","push(new#1, to_string)"]] },
  { called := "roll_back, an old output", program := fn_phases, params := names ["self"], round := some "is_none", upto := some "is_empty(new#1"
    tests := ["is_none","ne","is_ok","restore_absent"], watch := ["ne(","symlink_metadata(","restore_absent(","push("]
    words := ["is_none = true","push(new#1, must_use#2)"] :: each [[["is_none = false","ne(ok, next#4?.identity)"]],
      ["ne = true","push(new#1, must_use#2)"] :: each [[["ne = false","symlink_metadata(next#4?.original)"]],
        [["is_ok = true","push(new#1, must_use#3)"],["is_ok = false","restore_absent(next#4?.aside, next#4?.original)","restore_absent = *"],
          ["is_ok = false","restore_absent(next#4?.aside, next#4?.original)","restore_absent = Err","push(new#1, must_use#4)"]]]] },
  { called := "remove_tracked_output", program := fn_remove, params := names ["staging","output"], sets := ["_0"]
    tests := ["output.location","entry_identity","eq","ne","is_ok_and"]
    watch := ["unstage(","remove_if_same_file(","entry_identity(","eq(","ne(","is_ok_and(","remove_file("]
    words := ["output.location = Staged","unstage(staging, output.path)",
        "remove_if_same_file(output.location.staged.working, output.identity)","_0 := Ok{{}}"] ::
      each [[["output.location = *","entry_identity(output.path)"]],
        [["entry_identity = Err","eq(kind, remove_tracked_output)","eq = true","_0 := Ok{{}}"],
          ["entry_identity = Err","eq(kind, remove_tracked_output)","eq = false","_0 := Err{io_context}"]] ++
        each [[["entry_identity = Ok","ne(entry_identity.ok, output.identity)"]],[["ne = true","_0 := Err{msg}"],
          ["ne = false","is_ok_and(symlink_metadata, closure{})","is_ok_and = false","_0 := Err{msg}"],
          ["ne = false","is_ok_and(symlink_metadata, closure{})","is_ok_and = true","remove_file(output.path)"]]]] },
  { called := "remove_tracked_output, a regular file", program := fn_regular, params := closure, watch := ["is_file("], words := [["is_file(args.0)"]] },
  -- An exchange if the system has one. Else the old file goes aside and comes back if the new one cannot take its place.
  { called := "putting a file in place", program := fn_swap, params := names ["working","path"], sets := ["_0"]
    tests := ["symlink_metadata","eq","is_dir","exchange","call#1","call#2","rename#2","rename#4"]
    watch := ["symlink_metadata(","eq(","exchange(","call(","rename("]
    words := each [[["symlink_metadata(path)"]],
      ["symlink_metadata = Err","eq(kind, publish)","eq = true","rename(working, path)","_0 := Ok{None{}}"] ::
      ["symlink_metadata = Err","eq(kind, publish)","eq = false","_0 := Err{symlink_metadata.err}"] ::
      ["symlink_metadata = Ok","is_dir = true","_0 := Err{new#2}"] ::
      each [[["symlink_metadata = Ok","is_dir = false","exchange(working, path)"]],
        ["exchange = Ok","_0 := Ok{Some{to_owned}}"] ::
        each [[["exchange = Err","call(closure{working}, {exchange.err})"]],
          ["call#1 = true","rename(working, path)","_0 := Ok{None{}}"] ::
          each [[["call#1 = false","rename(path, ok_or_else?)"]],
            [["rename#2 = Err","call(closure{working}, {rename#2.err})","call#2 = false","_0 := Err{rename#2.err}"],
              ["rename#2 = Err","call(closure{working}, {rename#2.err})","call#2 = true","rename(working, path)","_0 := Ok{None{}}"],
              ["rename#2 = *","rename(working, path)","rename#4 = *","_0 := Ok{Some{ok_or_else?}}"],
              ["rename#2 = *","rename(working, path)","rename#4 = Err","rename(ok_or_else?, path)","_0 := Err{rename#4.err}"]]]]]] },
  { called := "whether the old file vanished", program := fn_vanished, params := closure, tests := ["eq"], watch := ["symlink_metadata("]
    words := [["eq = false"],["eq = true","symlink_metadata(self._0)"]] },
  { called := "restore_absent", program := fn_restore, params := names ["saved","destination"], watch := ["hard_link(","remove_file("]
    words := [["hard_link(saved, destination)","remove_file(saved)"]] }]
end Output

namespace Cache
open Control_bald_fast_relink_commit Control_bald_input_cache_store Control_bald_input_cache_format

/-- The steps of `prepare_patch` after which the cache may be sealed, each with what it does if the one before it went well. -/
def steps : List (String × String) := [("write_repair_fields","plan.cache, closure{self}"),("write_patch_fields","plan.output, closure{self}"),
  ("is_none_or","plan.cache.rename, closure{self}"),("reseal_notes","self"),("write_code_root","plan.cache, closure{self}")]

/-- The first `n` steps go well. -/
def good (n : Nat) : List String := ((steps.take n).map fun (f,x) => [s!"{f}({x})",f ++ " = true"]).flatten

def ready := "[write_code_root | const false]"

def items : List Item := [
  { called := "commit_null", program := fn_nullCommit, params := names ["par","cache","plan"], sets := ["_0"]
    tests := ["output_path","and_then","fast_completion"], watch := ["open(","and_then(","touch_modified(","publish(","mark_null("]
    words := each [[["open(cache)","and_then(open, closure{plan})"]],
      [["output_path = *"],["output_path = Some","touch_modified(output_path?)","and_then = *"],
        ["output_path = Some","touch_modified(output_path?)","and_then = Some","publish(and_then?, par, output_path?, plan.output_restored)"]],
      [["fast_completion = *"],["fast_completion = Some","mark_null(fast_completion?)"]],[["_0 := Ok{{}}"]]] },
  { called := "commit_null, what is prepared", program := fn_openNull, params := closure, watch := ["prepare_null("]
    words := [["prepare_null(args.0, self._0)"]] },
  { called := "commit_patch", program := fn_patch, params := names ["par","cache","plan"], tests := ["output_path","and_then"]
    watch := ["mark_fast_relink_committed(","open(","and_then(","settle_output_best_effort(","seal("]
    words := ["mark_fast_relink_committed(cache)","output_path = *"] ::
      each [[["mark_fast_relink_committed(cache)","output_path = Some","open(cache)","and_then(open, closure{plan})"]],
        [["and_then = *"],["and_then = Some","settle_output_best_effort(cache)","seal(and_then?, par, output_path?, plan.output.build_id)"]]] },
  { called := "commit_patch, what is prepared", program := fn_open, params := closure, watch := ["prepare_patch("]
    words := [["prepare_patch(args.0, self._0)"]] },
  { called := "prepare_null", program := fn_prepareNull, params := names ["self","plan"]
    tests := ["write_repair_fields","is_none_or","is_empty(plan.repairs)","is_none"]
    watch := ["write_repair_fields(","is_none_or(","reseal_notes(","then_some("]
    words := each [[["write_repair_fields(plan, closure{self})"]],["write_repair_fields = false"] ::
        each [[["write_repair_fields = true","is_none_or(plan.rename, closure{self})"]],[["is_none_or = false"],
          ["is_none_or = true","is_empty(plan.repairs) = false","reseal_notes(self)"],
          ["is_none_or = true","is_empty(plan.repairs) = true","is_none = false","reseal_notes(self)"],
          ["is_none_or = true","is_empty(plan.repairs) = true","is_none = true"]]],
      [["then_some([const true | reseal_notes | const false], PreparedNull{self})"]]] },
  { called := "publish a null link", program := fn_publishNull, params := names ["self","par","out","restored"]
    tests := ["restored","patched_identity","stat_output"]
    watch := ["patched_identity(","output_identity_patch(","write_header(","stat_output(","output_times_patch("]
    words := each [[["restored = true","patched_identity(par, self._0.cache, out, None{})"]],[["patched_identity = *"],
        ["patched_identity = Some","output_identity_patch(patched_identity?)","write_header(self._0, output_identity_patch)"]]] ++
      each [[["restored = false","stat_output(out)"]],[["stat_output = *"],["stat_output = Some",
        "output_times_patch(stat_output?.identity.mtime_ns, stat_output?.change_ns)","write_header(self._0, output_times_patch)"]]] },
  -- The cache may be sealed only if every step went well.
  { called := "prepare_patch", program := fn_prepare, params := names ["self","plan"], sets := ["_0"]
    tests := ["is_some","withdraw_identity",ready] ++ (steps.take 4).map (·.1), known := ["write_repair_fields","write_patch_fields","is_none_or","reseal_notes",ready]
    together :=
      let well (n : Nat) := (steps.take n).map (·.1 ++ " = true")
      (well 4 ++ [ready ++ " = true"]) :: (well 4 ++ [ready ++ " = false"]) ::
        (List.range 4).map fun n => well n ++ [s!"{((steps[n]?).getD ("","")).1} = false",ready ++ " = false"]
    watch := ["withdraw_identity("] ++ steps.map (·.1 ++ "(")
    words := ["is_some = true","withdraw_identity(self)","withdraw_identity = false","_0 := None{}"] ::
      each [[["is_some = false"],["is_some = true","withdraw_identity(self)","withdraw_identity = true"]],
        ((good 5).dropLast ++ [ready ++ " = true","_0 := Some{ReadyToSeal{self}}"]) :: ((good 5).dropLast ++ [ready ++ " = false","_0 := None{}"]) ::
        (List.range 4).map fun n => (good (n+1)).dropLast ++ [s!"{((steps[n]?).getD ("","")).1} = false",ready ++ " = false","_0 := None{}"]] },
  { called := "seal", program := fn_seal, params := names ["self","par","out","build_id"], tests := ["patched_identity"]
    watch := ["patched_identity(","seal_identity("]
    words := each [[["patched_identity(par, self._0.cache, out, build_id)"]],
      [["patched_identity = None"],["patched_identity = Some","seal_identity(self, patched_identity?)"]]] },
  { called := "seal_identity", program := fn_marker, params := names ["self","identity"]
    watch := ["crash_point(","output_identity_patch(","write_field("]
    words := [["crash_point()","output_identity_patch(identity)","write_field(self._0, seal_identity, offset, bytes)"]] },
  { called := "disown_output_best_effort", program := fn_bestEffort, params := names ["cache"], watch := ["disown_output("]
    words := [["disown_output(cache)"]] },
  -- Both keys of the cache are cleared, even if the first cannot be.
  { called := "disown_output", program := fn_disown, params := names ["cache"], sets := ["_0"], tests := ["zip"]
    watch := ["zip(","open_loaded_cache(","withdraw_rename_patch(","withdraw_strict_patch(","map(","collect("]
    words := [["zip(cache_path, loaded)","zip = *","_0 := Ok{{}}"],
      ["zip(cache_path, loaded)","zip = Some","open_loaded_cache(zip?.0, zip?.1.17)","withdraw_rename_patch()","withdraw_strict_patch()",
        "map([withdraw_rename_patch, withdraw_strict_patch], closure{ok_or_else?})","collect(into_iter)"]] },
  { called := "disown_output, a key", program := fn_writeKey, params := closure, watch := ["bytes(","offset(","write_all_at("]
    words := [["bytes(args.0)","offset(args.0)","write_all_at(self._0, bytes, offset)"]] },
  { called := "withdraw_strict_patch", program := fn_strict, watch := ["args_hash_patch("], words := [["args_hash_patch(const 0u64)"]] },
  { called := "withdraw_rename_patch", program := fn_renameKey, watch := ["rename_args_hash_patch("], words := [["rename_args_hash_patch(const 0u64)"]] }]
end Cache

namespace Again
open Control_bald_elf_replace_again LinkMapped

/-- `write_and_publish` for each outcome of the services that it calls, with the events of `LinkMapped` that a call stands for. -/
def outcome (s : Services) (parallel written : Bool) : List (String × List Event) :=
  let undone := [("publish_stage(state, cache_path, const false)",[Event.cancel]),("_0 := Err{into#1}",[.failure,.discard])]
  let start := if parallel then [("parallel = true",[]),("scope(closure{state, cache_path, write})",[.spawn,.write,.join])]
    else [("parallel = false",[]),("call_once(write, {})",[.write]),("stage_image(state, cache_path)",[.stage])]
  let test (what : String) (b : Bool) := (s!"{what} = {b}",[])
  -- The cache learns what this link wrote before others can see it.
  start ++ [("settle_written(cache, resolve)",[])] ++ test "is_err#1" (!written) :: if !written then undone else
  test "is_some#1" s.required :: (if s.required then [test "is_none" (!s.staged)] else []) ++
  if s.required && !s.staged then undone else
  ("publish(self.transaction, par)",[.publish]) :: test "is_err#2" (!s.published) :: if !s.published then undone else
  ("publish_stage(state, cache_path, is_some#2)",[if s.staged then .save else .cancel]) :: test "is_some#1" s.required ::
  (if s.required then [test "publish_stage#2" s.saved] else []) ++
  if s.required && !s.saved then [("_0 := Err{into#2}",[.failure,.discard])] else
  [("pending := const false",[.clear]),("filter([scope.1 | stage_image], closure{publish_stage#2})",[]),
    ("unwrap_or(filter, bald_elf_replace_state::UNPUBLISHED)",[if s.staged && s.saved then .stamp else .unpublished]),("_0 := Ok{Some{unwrap_or}}",[.ok])]

def all : List (Services × Bool × Bool) :=
  let bit := [false,true]
  bit.flatMap fun a => bit.flatMap fun b => bit.flatMap fun c => bit.flatMap fun d => bit.flatMap fun p => bit.map fun w => (⟨a,b,c,d⟩,p,w)

def items : List Item := [
  { called := "stage", program := fn_stage, params := names ["output","transaction","digest"], sets := ["_0"], watch := ["stage_for_patch("]
    words := [["stage_for_patch(output, transaction, digest, Executable{})",
      "_0 := Ok{ProvisionalImage{output: output, transaction: digest, pending: const true}}"]] },
  { called := "write_and_publish", program := fn_write, params := names ["self","par","state","cache_path","parallel","cache","write"]
    sets := ["_0","pending"], tests := ["parallel","is_err#1","is_some#1","is_none","is_err#2","publish_stage#2"]
    known := ["is_some#1"], together := [["is_some#1 = true","is_some#1 = true"],["is_some#1 = false","is_some#1 = false"]]
    watch := ["scope(","call_once(","stage_image(","settle_written(","publish(","publish_stage(","filter(","unwrap_or("]
    words := (all.map fun (s,p,w) => (outcome s p w).map (·.1)).eraseDups },
  { called := "write_and_publish, beside", program := fn_worker, params := closure, sets := ["_0"]
    watch := ["spawn_scoped(","call_once(","join(","unwrap_or("]
    words := [["spawn_scoped(args.0, closure{self._0, self._1})","call_once(self._2, {})","join(spawn_scoped)","unwrap_or(join, None{})",
      "_0 := {call_once, unwrap_or}"]] },
  { called := "write_and_publish, the stage", program := fn_spawn, params := closure, watch := ["stage_image("]
    words := [["stage_image(self._0, self._1)"]] },
  { called := "write_and_publish, the revision", program := fn_filter, params := closure, sets := ["_0"], words := [["_0 := self._0"]] },
  -- An output that was not published is taken back.
  { called := "drop", program := fn_discard, params := names ["self"], tests := ["self.pending"], watch := ["discard("]
    words := [["self.pending = false"],["self.pending = true","discard(self.transaction, self.output)"]] }]
end Again

def items := Link.items ++ Output.items ++ Cache.items ++ Again.items

/-- The tables of `LinkTransaction` and `LinkRollback`. They also have the errors that `?` returns, which no view shows. -/
def models : List (Model LinkTransaction.Event) := [
  ("run, after the link","",[("[call_mut | install] = Ok",[.linked]),("[call_mut | install] = Err",[.backendError]),
    ("record_cached",[.dependencies]),("complete_link = Ok",[.ok]),("complete_link = Err",[.err]),("complete_link",[.complete]),("commit(",[.commit]),
    ("[map_err | Err] = Ok",[.accepted]),("[map_err | Err] = Err",[.refused]),("rollback_output_reporting(self._35, transaction#2",[]),
    ("rollback_output",[.rollback]),("disown",[.abandon]),("finish",[.finish]),("_0 := Ok",[.success]),("_0 := Err",[.failure])],LinkTransaction.Mir.runtime),
  ("complete_link","",[("validate",[.validate]),("write_side",[.reports]),("write_dependency",[.dependency,.dependencyOk]),
    ("publish(",[.publish,.ok]),("notify",[.notify]),("_0 := Ok",[.success]),("_0 := Err",[.failure])],LinkTransaction.Mir.complete),
  ("rollback_output_reporting","",[("rollback(",[.rollback]),("rollback = *",[.ok]),("rollback = Err",[.err]),("report",[.report])],LinkTransaction.Mir.rollback),
  ("disown_failed_commit","",[("fast_relink_committed(",[.check]),("fast_relink_committed = true",[.fast]),
    ("fast_relink_committed = false",[.cold]),("disown",[.withdraw])],LinkTransaction.Mir.abandon),
  ("commit","",[("publish(",[.publish]),("publish = *",[.ok]),("publish = Err",[.err]),("new(",[.retain]),("take(get_mut",[.clear]),
    ("_0 := Ok",[.success]),("_0 := Err",[.failure])],LinkTransaction.Mir.commit),
  ("publish","",[("with(self.state, closure{self})",[.install,.ok]),("with(self.state, closure{with_c",[.saveRetractions]),("_0 := Ok",[.success]),
    ("_0 := Err",[.failure])],LinkTransaction.Mir.publish),
  ("publish, an output","",[("next = Some",[.item]),("next = None",[.done]),("take(",[.takeRecords]),("publish(publish",[.swap]),
    ("unstage(",[.unstage]),("map_err = Ok",[.ok]),("map_err = Err",[.err]),("map_err.ok = Some",[.displaced]),("map_err.ok = None",[.absent]),
    ("push(",[.save]),("location",[.restage]),("_0 := Ok",[.success]),("_0 := Err",[.failure])],LinkTransaction.Mir.rename),
  ("publish, a record","call_once(next#2?.0, {par}) push(with_capacity, next#2?.1)",[("call_once(",[.record]),("push(",[.queueRetraction])],LinkTransaction.Mir.record),
  ("roll_back, a record","",[("call_once(",[.retract])],LinkTransaction.Mir.retract),
  ("roll_back","",[("take(",[.clear]),("rev(into_iter#1",[.retractReverse]),("rev(into_iter#3",[.removeReverse]),("rev(into_iter#6",[.restoreReverse]),
    ("_0 := Ok",[.success]),("_0 := Err",[.failure])],LinkTransaction.Mir.phases),
  ("remove_tracked_output","",[("output.location = Staged",[.staged]),("output.location = *",[.visible]),("remove_if",[.removeWorking]),
    ("entry_identity(",[.identity]),("ne = true",[.other]),("ne = false",[.same]),("is_ok_and = true",[.regular]),("is_ok_and = false",[.other]),
    ("remove_file(",[.removeOutput])],LinkTransaction.Mir.remove),
  ("roll_back, an output","eq = false",[("remove_tracked_output(",[.remove]),("remove_tracked_output = *",[.ok]),
    ("remove_tracked_output = Err",[.err]),("push(",[.report])],LinkTransaction.Mir.rollbackItem),
  ("roll_back, an old output","",[("is_none = true",[.unknown]),("is_none = false",[.known]),("ne = true",[.other]),("ne = false",[.same]),
    ("is_ok = true",[.occupied]),("is_ok = false",[.statFailed]),("restore_absent(",[.restore])],LinkTransaction.Mir.restore),
  ("commit_null","",[("open(",[.openCache]),("and_then(",[.prepareIfOpen]),("touch",[.touch,.ok]),("and_then = Some",[.ready]),
    ("and_then = *",[.failed]),("publish(",[.publish]),("mark_null",[.mark]),("_0 := Ok",[.success])],LinkTransaction.Mir.nullCommit),
  ("prepare_null","",[("write_repair_fields(",[.repairs]),("write_repair_fields = false",[.invalid]),("is_none_or(",[.renameIfNeeded]),
    ("is_none_or = false",[.invalid]),("is_empty(plan.repairs) = false",[.changed]),("is_none = false",[.changed]),("is_none = true",[.unchanged]),
    ("reseal",[.checksum]),("then_some",[.test])],LinkTransaction.Mir.prepareNull),
  ("publish a null link","",[("restored = true",[.restored]),("restored = false",[.existing]),("patched_identity(",[.identity]),
    ("output_identity",[.writeMarker]),("write_header",[.write]),("stat_output(",[.stat]),("output_times",[.times])],LinkTransaction.Mir.publishNull),
  ("commit_patch","",[("mark_fast",[.mark]),("open(",[.openCache]),("and_then(",[.prepareIfOpen]),("and_then = Some",[.ready]),
    ("and_then = *",[.failed]),("settle",[.settle]),("seal(",[.seal])],LinkTransaction.Mir.patch),
  ("prepare_patch","",[("is_some = true",[.hasRoot]),("is_some = false",[.noRoot]),("withdraw_identity(",[.withdraw]),
    ("withdraw_identity = true",[.ok]),("withdraw_identity = false",[.err]),("write_repair_fields(",[.repairs]),("write_patch_fields(",[.fields]),
    ("is_none_or(",[.renameIfNeeded]),("reseal_notes(",[.checksum]),("write_code_root(",[.codeRoot]),(Cache.ready ++ " = true",[.goodFields]),
    (Cache.ready ++ " = false",[.badFields]),("write_repair_fields = false",[.invalid]),("write_patch_fields = false",[.invalid]),
    ("is_none_or = false",[.invalid]),("reseal_notes = false",[.invalid]),("_0 := Some",[.ready]),("_0 := None",[.failed])],LinkTransaction.Mir.prepare),
  ("seal","",[("patched_identity(",[.identity]),("patched_identity = None",[.absent,.failed]),("patched_identity = Some",[.present]),
    ("seal_identity(",[.writeMarker])],LinkTransaction.Mir.sealPatch),
  ("seal_identity","",[("crash",[.crashPoint]),("output_identity",[.identity]),("write_field",[.write])],LinkTransaction.Mir.marker),
  ("disown_output","",[("zip = Some",[.loaded]),("zip = *",[.absent]),("open_loaded",[.openCache,.ok]),("withdraw_rename",[.renameKey]),
    ("withdraw_strict",[.strictKey]),("map(",[.writeBoth]),("collect(",[.collect])],LinkTransaction.Mir.disown)]

def rollbacks : List (Model LinkRollback.Event) := [
  ("putting a file in place","",[("symlink_metadata(",[.stat]),("symlink_metadata = Ok",[.exists]),("symlink_metadata = Err",[.statError]),
    ("is_dir = true",[.directory]),("exchange(",[.exchange]),("exchange = Ok",[.swapped]),("exchange = Err",[.err]),("call#1 = true",[.vanished]),
    ("call#2 = true",[.vanished]),("rename(path, ok",[.aside]),("rename(ok",[.undo]),("rename(working",[.install]),("rename#2 = *",[.moved]),
    ("rename#2 = Err",[.err]),("rename#4 = *",[.installed]),("rename#4 = Err",[.err]),("_0 := Ok{Some",[.saved]),("_0 := Ok{None",[.installed,.vacant]),
    ("_0 := Err",[.failed])],LinkRollback.Mir.swap),
  ("restore_absent","",[("hard_link(",[.link,.linked]),("remove_file(",[.unlink])],LinkRollback.Mir.restore)]

/-- Tests whose outcomes are exchanged, to see that the check then fails. -/
def faults : List (String × String) := [("run, after the link","[call_mut | install]"),("run, after the link","[map_err | Err]"),
  ("rollback_output_reporting","rollback"),("disown_failed_commit","fast_relink_committed"),("commit","publish"),("publish, an output","publish#2"),
  ("remove_tracked_output","ne"),("putting a file in place","exchange"),("putting a file in place","rename#4"),("commit_null","and_then"),
  ("commit_patch","and_then"),("publish a null link","restored"),("prepare_patch",Cache.ready),("seal","patched_identity"),("disown_output","zip"),
  ("write_and_publish","is_err#2"),("write_and_publish","is_none"),("drop","self.pending")]

end TransactionCalls

open TransactionCalls in
def main : IO Unit := do
  let failed (t : List LinkTransaction.Event) : Bool := [some .failure,some .earlyError,some .err].contains t.getLast?
  CallPaths.modelled items models fun called t => called == "run, after the link" && t == [.earlyError] ||
    called != "run, after the link" && called != "commit" && failed t
  CallPaths.modelled items rollbacks fun _ t => [[.failed,.err,.install],[.failed,.err,.exchange],[.failed,.err,.link]].contains (t.reverse.take 3)
  for (s,parallel,written) in Again.all do
    unless (Again.outcome s parallel written).flatMap (·.2) == LinkMapped.mir s parallel written do
      throw (IO.userError "LinkMapped expects other events of write_and_publish")
  CallPaths.run "publication and rollback" items faults [] []
