import Decision
import LinkComdatMir
import LinkPrefilterMir
import Control_bald_resolve_comdat
import Control_bald_elf_replace_inputs
import Control_bald_elf_replace
import Control_bald_elf_replace_plan

open Aeneas.Control Observe

open Control_bald_resolve_comdat LinkComdat.Mir in
private def ownership : IO Unit := do
  -- The shards and the caller's other work share one scope. The masks are
  -- built from the same losers after it returns.
  require fn_groups [(49, "_58 = bald_resolve_comdat::dedup_comdats::{closure#4}"),
    (49, "end: read bald_resolve_types::NSHARDS"), (50, "_64 ← "), (50, "::collect"),
    (51, "_72 = &mut _64"), (51, "_73 = &_58"), (51, "closure#6} { _0: move _72, _1: move _73"),
    (51, "::in_place_scope_fifo"), (53, "_86 = &_64"), (54, "::discards")]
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
  require fn_masks [(1, "::enumerate"), (2, "discards::{closure} { _0: move _16 }"), (2, "::map"),
    (3, "::par_collect_ok")]
  require fn_key [(0, "copy (*_3).0")]
  require fn_lookup [(0, ".confirm"), (0, ".sig_len"), (0, "::same_name"),
    (0, "move _4, move _5, move _7, move _8")]
  require fn_owner [(35, ".comdat"), (36, "::entry"), (36, ".confirm"), (42, "LostGroup"),
    (42, ".members"), (44, ".confirm"), (44, ".sig_len")]
  sequences "COMDAT group" fn_owner 2
    (fun b => [(35, bit (b 0)), (37, arm (b 1) "Occupied" "Vacant")])
    (fun b => match action (b 0) (b 1) with | .skip => [] | a => [a])
    [(42, "::push", .lose), (44, "::insert", .insert)]
    { entry := 35, stop := [27] } [35, 37]
  require fn_fresh [(0, "::len"), (1, "::from_elem"), (1, "const " ++ bit initial)]
  require fn_fill [(23, "get_or_insert_with"), (24, "::deref_mut"), (25, ".members"),
    (25, "::mark_members"), (25, "move _50, move _53")]
  sequences "COMDAT mask result" fn_fill 1 (fun b => [(26, bit (b 0))])
    (fun b => if b 0 then [0] else [0,1])
    [(25, "::mark_members", 0), (33, "Result::Err", 1)]
    { entry := 23, stop := [18,36] } [26]
  require fn_mark [(2, "::next"), (4, "_0 = const true"), (5, "::index"),
    (6, "::len"), (7, "move _13 >= move _14"), (10, "_16 = copy _10")]
  for n in [0, 1, 7] do
    for i in [n-1, n, n+1] do
      decisions "COMDAT member" fn_mark 0 (fun _ => [(7, bit (decide (i ≥ n)))])
        (fun _ => mark i n)
        [(8, "_0 = const false", none), (10, "(*_1)[copy _16] = const true", some true)]
        { entry := 5, stop := [2,9] } [7]


open Control_bald_elf_replace_inputs LinkPrefilter.Mir in
private def archives : IO Unit := do
  require fn_wanted [(1, "::name_key")]
  require fn_objects [(0, ".objects")]
  require fn_names [(0, "::as_str")]
  require fn_split [(0, "::rsplit_once")]
  require fn_metadata [(0, ".len"), (0, ".h"), (0, ".c"), (0, "::contains")]
  require fn_named [(0, "::is_empty"), (4, "::any"), (8, "::stable")]
  for placed in [false, true] do
    decisions "named" fn_named 2 (fun b => [(1, bit (b 0)), (5, bit (b 1))])
      (fun b => named (b 0) (b 1) placed)
      [(7, "_0 = const true", true), (10, "::contains", placed)]
      {} (if placed then [] else [1, 5])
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

open Control_bald_elf_replace Control_bald_elf_replace_plan LinkPrefilter.Mir in
private def movement : IO Unit := do
  require fn_layout [(141, "::publish"), (143, ".retired"), (143, "::clone"),
    (149, ".address"), (149, ".room"), (149, ".shared")]
  sequences "retirement" fn_layout 1 (fun b => [(142, arm (b 0) "Some" "*")])
    (fun b => record 7 (1, if b 0 then some (2, 3) else none))
    [(145, "::push", 7)] { entry := 141, stop := [149] } [142]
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
