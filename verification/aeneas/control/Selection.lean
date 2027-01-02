import Decision
import LinkPrefilterMir
import Control_bald_resolve_comdat
import Control_bald_elf_replace_inputs
import Control_bald_elf_replace
import Control_bald_elf_replace_plan
import Control_bald_elf_replace_plan_definitions

open Aeneas.Control Observe

open Control_bald_resolve_comdat in
/-- `ComdatWalk` proves `walk_shard` and `file_mask`. This checks what calls
them, and the table that the proof models as a list. -/
private def ownership : IO Unit := do
  -- The caller's work returns directly, through a join, or through the shard scope.
  -- If the election declines the input, the shard scope receives only a no-op.
  require fn_empty [(0, ".comdat_groups"), (0, "::is_empty")]
  require fn_route [(1, "::all"), (12, "_36 = move _11"), (12, "_0 = (move _30, move _36)"), (3, "_12 = move _5"), (3, "::call_once"),
    (34, "::len"), (35, "_37 = move _38 >= const 32usize"),
    (36, "_44 = bald_resolve_comdat::dedup_comdats::{closure#2}"),
    (36, "_48 = move _5"), (36, "::join"), (36, "move _43, move _44, move _48"),
    (37, "_40 = move _42.0"), (37, "_41 = move _42.1"),
    (39, "_49 = move (_40 as variant core::option::Option::Some)._0"),
    (39, "_50 = move _49"), (39, "_51 = move _41"), (39, "_0 = (move _50, move _51)"),
    (47, "_58 = bald_resolve_comdat::dedup_comdats::{closure#3}"),
    (47, "move _54, move _55, move _56, move _57, move _58"),
    (48, "_52 = move _53.0"), (48, "_59 = move _41"), (48, "_0 = (move _52, move _59)"),
    (66, "_64 = move _5"), (66, "move _60, move _61, move _62, move _63, move _64")]
  sequences "COMDAT selection" fn_route 3
    (fun b => [(2, bit (b 0)), (35, bit (b 1)), (38, arm (b 2) "Some" "*")])
    (fun b => if b 0 then ["beside", "linkonce"] else if !b 1 then ["shards"]
      else if b 2 then ["join", "selected"] else ["join", "retry"])
    [(3, "::call_once", "beside"), (7, "::dedup_linkonce", "linkonce"), (36, "::join", "join"),
     (39, "_0 = (move _50", "selected"), (47, "::sharded", "retry"), (66, "::sharded", "shards")]
    {} [2,35,38]
  require fn_parallel [(0, "::by_file"), (0, "move _4, move _5, move _6, move _7")]
  require fn_nop [(0, "_0 = ()")]
  -- A failed election returns before any masks are made. Once elected, retain
  -- errors from the per-file mask construction, too.
  require fn_direct [(0, "::group_files"), (1, "_15 = &_5"), (1, "::as_deref"), (2, "::unwrap_or"),
    (3, "bald_comdat_election::select"), (3, "move _10, move _11, move _12"), (4, "::branch"),
    (6, "_7 = move _21"), (9, "::enumerate"), (10, "_30 = &_7"),
    (10, "by_file::{closure} { _0: move _30"), (10, "move _25, move _29"),
    (11, "move _23, move _24"), (12, "_32 = move _22"),
    (12, "by_file::{closure#1}"), (12, "move _32, move _33"),
    (13, "Option::Some { _0: move _31")]
  sequences "COMDAT materialization" fn_direct 1 (fun b => [(5, residual (b 0))])
    (fun b => if b 0 then ["select", "declined"] else ["select", "masks", "finish", "selected"])
    [(3, "bald_comdat_election::select", "select"), (11, "::par_collect_ok", "masks"),
     (12, "::map", "finish"), (13, "Option::Some", "selected"), (24, "::from_residual", "declined")]
    {} [5]
  require fn_byFile [(0, "_4 = copy _3.0"), (0, "_5 = copy _3.1"),
    (2, "_11 = copy (*(*_5)).comdat_groups"), (2, "_16 = copy _4"), (2, "::len"),
    (3, "::file"), (3, "move _15, move _16, move _17"), (4, "::enumerate"),
    (7, "::next"), (15, "::Some)._0.0"), (15, "::Some)._0.1"), (15, "_25 = copy _24"),
    (16, "comdat_bytes"), (16, "_30 = copy _23"), (19, "::add_bytes"),
    (20, "_7 = move _31"), (20, "_36 = &mut _6"), (20, ".sections"),
    (21, "_39 = &(*_11)"), (21, "_41 = copy _23"), (21, "::from_usize_unchecked"),
    (22, "move _35, move _37, move _39, move _40")]
  sequences "COMDAT per-file loser" fn_byFile 2
    (fun b => [(15, bit (b 0)), (23, bit (b 1))])
    (fun b => if !b 0 then [] else if b 1 then ["count", "mark"] else ["count", "mark", "error"])
    [(19, "::add_bytes", "count"), (22, "::mark_group", "mark"), (30, "::Err", "error")]
    { entry := 15, stop := [7,33] } [15,23]
  require fn_mergeFiles [(1, "::unzip"), (3, "::dedup_linkonce"), (3, "_15 = move _4"),
    (4, "_17 = move _5"), (4, "::followed_away"), (4, "move _9, move _10, move _11, move _17")]
  -- The shards and the caller's other work share one scope. The masks are
  -- built from the same losers after it returns.
  require fn_groups [(7, "_21 = bald_resolve_comdat::sharded::{closure#2}"),
    (7, "end: read bald_resolve_types::NSHARDS"), (8, "_27 ← "), (8, "::collect"),
    (9, "_35 = &mut _27"), (9, "_36 = &_21"), (9, "closure#4} { _0: move _35, _1: move _36"),
    (9, "::in_place_scope_fifo"), (11, "_49 = &_27"), (12, "::discards")]
  require fn_queue [(0, "&mut (*_1._0)"), (1, "::iter_mut"), (2, "::enumerate"), (5, "::next"),
    (12, "::Some)._0.0"), (12, "::Some)._0.1"), (12, "_17 = &(*_1._1)"),
    (12, "closure#4}::{closure} { _0: move _16, _1: copy _17, _2: copy _15 }"),
    (7, "closure#4}::{closure#1} { _0: move _24, _1: move _1._3 }")]
  require fn_beside [(0, "_7 = move _1._1"), (0, "::call_once"),
    (1, "Option::Some { _0: move _6"), (3, "(*_1._0) = move _5")]
  -- Every slot queues its own shard. The other work comes after the last one.
  sequences "COMDAT queue" fn_queue 1 (fun b => [(6, arm (b 0) "Some" "None")])
    (fun b => if b 0 then [0] else [1])
    [(12, "::spawn_fifo", 0), (7, "::spawn_fifo", 1)]
    { entry := 6, stop := [5, 9] } [6]
  require fn_store [(0, "_8 = copy _1._2"), (0, "closure#2}"), (0, "::call"),
    (2, "(*_1._0) = move _5")]
  require fn_masks [(1, "::enumerate"), (2, "::with_min_len"), (2, "move _12, const 32usize"),
    (3, "_16 = bald_resolve_comdat::discards::{closure}"), (3, "_18 = &(*_4)"),
    (3, "discards::{closure#1} { _0: move _18 }"), (3, "::map_init"), (3, "move _11, move _16, move _17"),
    (4, "::par_collect_ok"), (4, "move _9, move _10")]
  require fn_initial [(0, "_3 = [const 0usize; 16usize]"), (0, "_0 = (read core::num::{usize}::MAX, move _3)")]
  require fn_key [(0, "copy (*_3).0")]
  require fn_lookup [(0, "_4 = copy (*_3).0"), (0, "_6 = copy (*_3).1"), (0, "_7 = copy (*(*_1)._0)"),
    (0, "_9 = copy (*(*_1)._1)"), (0, "::same_name"), (0, "move _4, move _5, move _7, move _8")]
  -- The table keeps the hash and length of each signature that was not there yet.
  require fn_repeats [(0, "_6 = copy _2"), (0, "_8 = &_2"), (0, "_9 = &_3"), (0, "::entry"),
    (0, "move _5, move _6, move _7, move _10"), (3, "_14 = (move _15, move _16)"),
    (3, "_15 = copy _2"), (3, "_16 = copy _3"), (3, "::insert"), (3, "move _13, move _14")]
  sequences "COMDAT signature" fn_repeats 1 (fun b => [(1, arm (b 0) "Occupied" "Vacant")])
    (fun b => if b 0 then ["found"] else ["insert","new"])
    [(2, "_0 = const true", "found"), (3, "::insert", "insert"), (4, "_0 = const false", "new")]
    { entry := 1, stop := [5] } [1]
  -- One walk over all files with an empty table, then a sort by file if they were reordered.
  require fn_owner [(5, "Signatures { _0: move _11 }"), (8, "_25 = &(*(*_1)._0)"), (8, "_29 = &(*(*_1)._4)"),
    (8, "::as_deref"), (9, "::unwrap_or"), (10, "_33 = copy _3"), (10, "::walk_shard"),
    (10, "move _25, move _26, move _33, move _34, move _36, move _38"), (14, "closure#2}::{closure#2}"),
    (17, "_0 = move _16")]
  sequences "COMDAT shard" fn_owner 1 (fun b => [(12, bit (b 0))])
    (fun b => ["walk"] ++ if b 0 then ["sort"] else [])
    [(10, "::walk_shard", "walk"), (14, "::sort_unstable_by_key", "sort")]
    { entry := 10, stop := [19] } [12]
  -- Reuse the returned indices only for the next file after a successful call.
  require fn_fill [(0, "_3 = noretag move _2.0"), (0, "_4 = noretag move _2.1"),
    (0, "_5 = &mut (*_3).0"), (0, "_6 = &mut (*_3).1"), (0, "_7 = copy _4.0"), (0, "_8 = copy _4.1"),
    (0, "_10 = copy _7"), (0, "::from_usize_unchecked(move _10)"),
    (1, "_12 = copy (*_5)"), (1, "_13 = copy _7"), (1, "_11 = move _12 != move _13"),
    (1, "_15 = &(*(*_1)._0)"), (1, "_16 = copy _9"), (1, "_17 = &(*(*(*_8)).comdat_groups)"),
    (1, "_19 = &(*(*(*_8)).sections)"), (1, "::len"), (1, "(move _19)"),
    (2, "_21 = &mut (*_6)"), (2, "_20 = unsize_cast"), (2, "(move _21)"), (2, "_22 = copy _11"),
    (2, "::file_mask"), (2, "move _15, move _16, move _17, move _18, move _20, move _22"),
    (4, "(*_5) = read core::num::{usize}::MAX"), (16, "_24 = copy _7"),
    (16, "_25 = copy _24 panic.+ const 1usize"), (16, "(*_5) = move _25")]
  sequences "COMDAT mask result" fn_fill 1 (fun b => [(3, arm (b 0) "Some" "None")])
    (fun b => if b 0 then ["mask"] else ["refuse"])
    [(16, "Result::Ok", "mask"), (9, "Result::Err", "refuse")]
    { entry := 3, stop := [20] } [3]

open Control_bald_elf_replace_inputs LinkPrefilter.Mir in
private def archives : IO Unit := do
  require fn_wanted [(1, "::name_key")]
  require fn_objects [(0, ".objects")]
  require fn_names [(0, "::as_str")]
  require fn_split [(0, "::rsplit_once")]
  require fn_metadata [(0, ".len"), (0, ".h"), (0, ".c"), (0, "::contains")]
  require fn_named [(0, "::meta"), (1, "::is_empty"), (4, "::meta"), (6, "::any"), (10, "::stable")]
  for placed in [false, true] do
    decisions "named" fn_named 2 (fun b => [(2, bit (b 0)), (7, bit (b 1))])
      (fun b => named (b 0) (b 1) placed)
      [(9, "_0 = const true", true), (12, "::contains", placed)]
      {} (if placed then [] else [2, 7])
  require fn_holding [(7, "::default"), (13, "::mapped"), (15, "::tables_of"),
    (26, "::strip_suffix"), (29, "::call"), (30, "::entry"), (31, "::or_default"),
    (32, "copy (*_44) | move _39")]
  require fn_choose [(0, "::get")]
  for own in [false, true] do
    for seen in [false, true] do
      for next in [false, true] do
        decisions "retain archive" fn_choose 1 (fun b => [(1, arm (b 0) "Some" "None")])
          (fun b => keep own (if b 0 then [seen, next] else []))
          [(2, "::call", own), (4, "_0 = copy _8", seen || next)]

open Control_bald_elf_replace Control_bald_elf_replace_plan Control_bald_elf_replace_plan_definitions LinkPrefilter.Mir in
private def movement : IO Unit := do
  require fn_names [(25, "::publish"), (27, ".retired"), (27, "::clone"),
    (33, ".address"), (33, ".room"), (33, ".shared")]
  sequences "retirement" fn_names 1 (fun b => [(26, arm (b 0) "Some" "*")])
    (fun b => record 7 (1, if b 0 then some (2, 3) else none))
    [(29, "::push", 7)] { entry := 25, stop := [33] } [26]
  require fn_layout [(71, "definitions::names"), (72, "::push")]
  require fn_project [(0, "&(*_3).0"), (0, "_0 = copy _4")]
  require fn_pending [(0, "::contains"), (1, "_0 = ~(move _4)")]
  require fn_moves [(2, "::map"), (3, "::filter"), (4, "::cloned"), (5, "::collect"),
    (6, "::is_empty"), (10, "Movement::Addresses"), (11, "Refused::Moves")]
  decisions "pending" fn_moves 2
    (fun b => [(7, bit (!b 0 && !b 1))])
    (fun b => request [1,2] ((if b 0 then [] else [1]) ++ (if b 1 then [] else [2])) |>.isSome)
    [(8, "Result::Ok", false), (12, "Result::Err", true)] {} [7]

def main : IO Unit := do
  ownership
  archives
  movement
  IO.println "Checked COMDAT owners and masks, cache filtering, retirement and movement requests."
