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
  -- The shards and the caller's other work share one scope. The masks are
  -- built from the same losers after it returns.
  require fn_groups [(41, "_52 = bald_resolve_comdat::dedup_comdats::{closure#4}"),
    (41, "end: read bald_resolve_types::NSHARDS"), (42, "_58 ← "), (42, "::collect"),
    (43, "_66 = &mut _58"), (43, "_67 = &_52"), (43, "closure#6} { _0: move _66, _1: move _67"),
    (43, "::in_place_scope_fifo"), (45, "_80 = &_58"), (46, "::discards")]
  require fn_queue [(0, "&mut (*_1._0)"), (1, "::iter_mut"), (2, "::enumerate"), (5, "::next"),
    (12, "::Some)._0.0"), (12, "::Some)._0.1"), (12, "_17 = &(*_1._1)"),
    (12, "closure#6}::{closure} { _0: move _16, _1: copy _17, _2: copy _15 }"),
    (7, "closure#6}::{closure#1} {")]
  -- Every slot queues its own shard. The other work comes after the last one.
  sequences "COMDAT queue" fn_queue 1 (fun b => [(6, arm (b 0) "Some" "None")])
    (fun b => if b 0 then [0] else [1])
    [(12, "::spawn_fifo", 0), (7, "::spawn_fifo", 1)]
    { entry := 6, stop := [5, 9] } [6]
  require fn_store [(0, "_8 = copy _1._2"), (0, "closure#4}"), (0, "::call"),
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
    (10, "move _25, move _26, move _33, move _34, move _36, move _38"), (14, "closure#4}::{closure#2}"),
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
