import Decision
import LinkAllocationMir
import Control_bald_elf_replace_spans
import Control_bald_elf_replace_plan

open Aeneas.Control Observe LinkAllocation.Mir Control_bald_elf_replace_spans

private def insertion : IO Unit := do
  require fn_order [(0, "&(*_1).size"), (0, "&(*_2).size"), (2, "&(*_1).start"), (2, "&(*_2).start")]
  sequences "room order" fn_order 1 (fun b => [(1, arm (b 0) "Equal" "*")])
    (fun b => if b 0 then ["size", "start"] else ["size"])
    [(0, "::cmp", "size"), (2, "::cmp", "start")] {} [1]
  require fn_invalidates [(0, "copy _3.0"), (0, "_0 = move _5 >= move _6")]
  require fn_give [(1, ".last_miss"), (1, "::is_some_and"), (3, "Option::None")]
  sequences "insert" fn_give 2
    (fun b => [(2, bit (b 0 && b 1))])
    (fun b => if b 0 && invalidate ⟨if b 1 then 8 else 7, 0⟩ ⟨8,1⟩ then ["give","clear"] else ["give"])
    [(0, "::insert", "give"), (3, ".last_miss = move _10", "clear")] {} [2]
  require fn_release [(0, "Room}::new"), (2, "::len"), (3, "<="), (7, "::index_mut")]
  sequences "release" fn_release 2
    (fun b => [(1, arm (b 0) "Some" "*"), (3, bit (b 1))])
    (fun b => if !b 0 then [] else if b 1 then ["resize","give"] else ["give"])
    [(4, "::resize_with", "resize"), (8, "::give", "give")] {} [1,3]

-- Bits stand for a cached miss, nonempty set, first room fits,
-- another candidate fits, and the tail reaches the sliver threshold.
private def search (b : Bits) : List String :=
  if b 0 then ["cached"]
  else if !b 1 then ["first","empty"]
  else
    let finish := ["clear"] ++ (if retain ⟨if b 4 then sliver else sliver - 1, 0⟩ then ["tail"] else [])
      ++ ["success"]
    if b 2 then ["first","place","pop"] ++ finish
    else ["first","place","range","limit","search"] ++
      (if b 3 then ["remove"] ++ finish else ["miss"])

private def reservation : IO Unit := do
  require fn_candidate [(0, "Room}::place"), (0, "move _6, move _7, move _8"), (1, "::map")]
  require fn_found [(0, "_0 = (move _4, move _5)")]
  require fn_take [(0, ".last_miss"), (0, "::eq"), (10, "start: const 0u64"),
    (11, "const " ++ toString limit ++ "usize"), (16, "Option::None"), (16, "copy _12.size"),
    (16, ">= const " ++ toString sliver ++ "u64"), (21, "Option::Some")]
  sequences "free rooms" fn_take 5
    (fun b => [(1, bit (b 0)), (5, residual (!b 1)), (7, arm (b 2) "Some" "*"),
      (13, arm (b 3) "Some" "*"), (16, bit (b 4))])
    search [(2, "Option::None", "cached"), (3, "::first", "first"), (6, "::place", "place"),
      (8, "::pop_first", "pop"), (10, "::range", "range"), (11, "::take", "limit"),
      (12, "::find_map", "search"), (14, "::remove", "remove"), (16, ".last_miss = move _49", "clear"),
      (17, "::insert", "tail"), (20, "Option::Some", "success"), (21, ".last_miss = move _34", "miss"),
      (22, "::from_residual", "empty")] {} [1,5,7,13,16]
  require fn_reserve [(0, "::new"), (1, "::unwrap_or"), (1, "::MIN"), (2, "::iter"), (3, "::find_map")]
  require fn_kind [(1, "::get_mut")]
  decisions "kind" fn_kind 1 (fun b => [(3, residual (!b 0))]) (fun b => b 0)
    [(4, "FreeRooms}::take", true), (6, "::from_residual", false)] {} [3]

open Control_bald_elf_replace_plan in
private def handoff : IO Unit := do
  require fn_layout [(402, "::kinds"), (404, "!= read bald_elf_types::SHT_NOBITS"),
    (407, "== const 0u64"), (409, "Option::None"), (411, "copy _167.size"),
    (411, "copy _167.align"), (414, "copy _167.size"), (414, "copy _167.align"), (453, "::is_some")]
  let skip := fun (b : Bits) => bypass (b 0) (if b 1 then 0 else 1)
  sequences "room or cursor" fn_layout 4
    (fun b => [(406, bit (b 0)), (407, bit (b 1)), (413, arm (!skip b && b 2) "Some" "None"),
      (416, residual (b 3))])
    (fun b => if !skip b && b 2 then ["room","reuse"] else
      (if skip b then [] else ["room"]) ++ ["cursor", if b 3 then "error" else "append"])
    [(411, "Own}::take", "room"), (452, "Option::Some", "reuse"), (414, "Cursor}::take", "cursor"),
      (417, "ControlFlow::Continue", "append"), (419, "::from_residual", "error")]
    { entry := 406, stop := [417,419,452] } [406,407,413,416]

def main : IO Unit := do
  insertion
  reservation
  handoff
  IO.println "Checked room order, cached misses, bounded search and cursor fallback."
