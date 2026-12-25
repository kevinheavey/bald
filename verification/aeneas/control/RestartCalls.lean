import CallPaths
import Control_bald_resolve_extract
import Control_bald_resolve_group_libraries
import Control_bald_resolve_lazy_buffers

/-!
When the selection of archive members is given up and started again. `LldWatch` proves what each decision is. Here, `CallPaths` finds
by name what follows from it: every new attempt forgets the last one, gets the final order and starts from the inputs alone.
-/
namespace RestartCalls
open CallPaths
open Control_bald_resolve_extract

def select : Item where
  called := "select"
  program := fn_select
  params := names ["par","storage","files","roots","pre","on_parsed","why","catalog","values","globs"]
  without := [("roots.ld_lld","true")]
  words := []

def items : List Item := [
  { called := "again", program := fn_again, params := names ["shared","link","chosen","reports","order"], sets := ["chosen"]
    watch := ["forget_attempt(","call(","eager_inputs(","extract("]
    words := [["forget_attempt(shared.0, shared.1, as_deref_mut, shared.2)","call(order, {})","chosen := call",
      "eager_inputs(link.files)","extract(shared.0, link, shared.1, eager_inputs, chosen, reports)"]] },
  { called := "reset_states", program := Control_bald_resolve_lazy_buffers.fn_reset, params := names ["slots","par"]
    watch := ["iter(","for_each("], words := [["iter(par, slots.states)","for_each(iter, closure{})"]] },
  { called := "reset_states, a name", program := Control_bald_resolve_lazy_buffers.fn_clear, params := closure, watch := ["store("]
    words := [["store(args.0.regular, const 0u8, Relaxed{})","store(args.0.shared, const 0u8, Relaxed{})"]] },
  -- `call` makes the order of GNU ld's scan.
  { select with
    called := "select, the first attempt", without := [], round := some "is_partitioned", upto := some "replays_gnu"
    tests := ["scans_first","replays_lld"]
    watch := ["stops_early()","scans_first()","compact()","initial_choice(","call()","extract()","replays_lld()","again()"]
    words := each [[["stops_early","scans_first"]],
      [["scans_first = true","call"],["scans_first = false","compact","initial_choice(roots.ld_lld, compact)"]],[["extract","replays_lld"]],
      [["replays_lld = false"],["replays_lld = true","again"]]] },
  { select with
    called := "select, in order for GNU ld", round := some "replays_gnu", upto := some "out_of_order", tests := ["replays_gnu"]
    watch := ["replays_gnu()","again()","out_of_order()"]
    words := each [[["replays_gnu"]],[["replays_gnu = false"],["replays_gnu = true","again"]],[["out_of_order"]]] },
  { select with
    called := "select, late references", round := some "out_of_order", upto := some "update", tests := ["out_of_order#1","requires_replay"]
    watch := ["out_of_order()","requires_replay()","again()","update()"]
    words := each [[["out_of_order"]],[["out_of_order#1 = true","again"],["out_of_order#1 = false","requires_replay","requires_replay = true","again"],
      ["out_of_order#1 = false","requires_replay","requires_replay = false"]],[["update"]]] },
  -- A selection can stand if a group shows a library late, but not with inputs from LTO.
  { select with
    called := "select, libraries in groups", round := some "update", upto := some "new(files, collect_eager_seeds"
    tests := ["update#1","roots.lto.count == const 0usize","may_stand","selection_stands","out_of_order#2"]
    watch := ["update()","may_stand()","selection_stands()","again()","out_of_order()"]
    words := ["update","update#1 = false"] ::
      let lto := "roots.lto.count == const 0usize"
      each [[["update","update#1 = true"]],[s!"{lto} = true","may_stand","may_stand = true","selection_stands","selection_stands = true"] ::
        each [[[s!"{lto} = false"],[s!"{lto} = true","may_stand","may_stand = false"],
            [s!"{lto} = true","may_stand","may_stand = true","selection_stands","selection_stands = false"]],
          [["again","out_of_order"]],[["out_of_order#2 = false"],["out_of_order#2 = true","again"]]]] },
  { select with
    called := "select, conditional libraries", round := some "clone(dso_shadows", upto := some "is_empty([extract", watch := ["again()"]
    tests := ["[later_conditional_reference | const false]","in_order"]
    words :=
      let later := "[later_conditional_reference | const false]"
      [[s!"{later} = false"],[s!"{later} = true","in_order = true"],[s!"{later} = true","in_order = false","again"]] },
  -- This attempt binds the names of members anew before it starts, so it is written out.
  { select with
    called := "select, names that a library hides", round := some "newly_shadowed", upto := some "reselected", tests := ["newly_shadowed"]
    without := select.without ++ [("update#2","false")]
    watch := ["newly_shadowed()","forget_attempt()","resolve_lazy_members()","call()","eager_inputs()","extract()"]
    words := [["newly_shadowed","newly_shadowed = false"],
      ["newly_shadowed","newly_shadowed = true","forget_attempt","resolve_lazy_members","call","eager_inputs","extract"]] },
  { select with
    called := "select, libraries that a script needs", round := some "script_replay", upto := some "is_empty([seed", tests := ["script_replay"]
    watch := ["script_replay()","again()"]
    words := [["script_replay","script_replay = *"],["script_replay","script_replay = Some","again"]] },
  -- A library that the last selection needs is shown from the pass that asked on.
  { called := "update, a library", program := Control_bald_resolve_group_libraries.fn_update, round := some "at_group_read"
    params := names ["libraries","par","keys","files","lazy","live","chosen"], tests := ["at_group_read"]
    watch := ["at_group_read()","show(libraries, "]
    words := [["at_group_read","at_group_read = false"],["at_group_read","at_group_read = true","show(libraries, next#3?.0, next#2?)"]] },
  { called := "show", program := Control_bald_resolve_group_libraries.fn_show, params := names ["libraries","library","pass"]
    watch := ["index_mut("], sets := ["index_mut"], words := [["index_mut(libraries.passes, library)","index_mut := Some{pass}"]] },
  { called := "extract, its end", program := fn_drain, round := some "ends", upto := some "note_followed", tests := ["ends"]
    watch := ["ends()","note_followed()"], words := [["ends","ends = true","note_followed"],["ends","ends = false"]] }]

def faults : List (String × String) := [("select, the first attempt","scans_first"),("select, the first attempt","replays_lld"),
  ("select, in order for GNU ld","replays_gnu"),("select, late references","out_of_order#1"),("select, late references","requires_replay"),
  ("select, libraries in groups","may_stand"),("select, libraries in groups","selection_stands"),("select, libraries in groups","out_of_order#2"),
  ("update, a library","at_group_read"),("select, conditional libraries","in_order"),("select, names that a library hides","newly_shadowed"),("extract, its end","ends")]

end RestartCalls

def main : IO Unit := CallPaths.run "Retries of the archive selection" RestartCalls.items RestartCalls.faults [] []
