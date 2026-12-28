import Decision
import Control_bald_binary_read
import Control_bald_elf_replace_elf
import Control_bald_elf_replace_image
import Control_bald_elf_replace_relr
import Control_bald_elf_replace_stage
import Control_bald_elf_replace_tables

/-! Check the production callers around the functional proofs in
check-relr-aeneas.sh. External operation outcomes are explicit inputs.
This also covers the parts on either side of the Rust harness cuts. -/
open Aeneas.Control Observe

open Control_bald_elf_replace_elf Control_bald_elf_replace_image Control_bald_binary_read in
private def reader : IO Unit := do
  for (wrapper, load, ty) in [(fn_u16, fn_read16, "u16"), (fn_u32, fn_read32, "u32"), (fn_u64, fn_read64, "u64")] do
    require wrapper [(0, s!"bald_binary_read::read_{ty}_le")]
    require load [(0, s!"::size_of<{ty}>"), (1, "::slice"), (4, "::try_into"), (8, "::from_le_bytes")]
  require fn_span [(0, "bald_binary_read::slice_u64")]
  require fn_slice64 [(0, "::try_from"), (4, "::try_from"), (8, "::slice")]
  require fn_slice [(0, "::range_end"), (3, "::index")]
  require fn_endOfRange [(0, "::checked_add"), (1, "::filter")]
  require fn_inBounds [(0, "::len"), (1, "<=")]
  require fn_headers [(13, "const 32usize"), (42, "const 56usize"), (55, ".phnum"),
    (55, "::map"), (56, "::collect")]
  require fn_header [(0, "::checked_mul"), (0, "::SEGMENT_SIZE"), (6, "Segment}::read")]
  require fn_segment [(0, "::u32_at"), (3, "const 4usize"), (6, "const 8usize"),
    (9, "const 16usize"), (12, "const 32usize"), (15, "const 40usize"), (18, "const 48usize")]
  require fn_parse [(0, "::parse"), (12, "::find"), (12, "closure#2"), (13, "closure#3"), (15, "::transpose")]
  require fn_dynamicHeader [(0, "::PT_DYNAMIC")]
  require fn_directory [(2, "::DYN_SIZE"), (2, ".filesz"), (10, "const 8usize"),
    (13, "::DT_NULL"), (13, ".tag"), (16, "::DYN_SIZE")]
  sequences "dynamic record" fn_directory 5
    (fun b => [(2, bit (b 0)), (6, residual (b 1)), (9, residual (b 2)),
               (12, residual (b 3)), (13, bit (b 4))])
    (fun b =>
      if !b 0 then ["done"] else
      if b 1 then ["cast"] else
      if b 2 then ["cast", "tag"] else
      if b 3 then ["cast", "tag", "value"] else
      ["cast", "tag", "value"] ++ if b 4 then ["done"] else ["append", "advance"])
    [(3, "::try_from", "cast"), (7, "::u64_at", "tag"), (10, "::u64_at", "value"),
     (15, "::push", "append"), (16, "panic.+", "advance"), (28, "Some", "done")]
    { entry := 2, iteration := true } [2, 6, 9, 12, 13]
  require fn_byTag [(0, ".tag"), (0, "==")]
  require fn_located [(0, ".value"), (0, "copy (*_3).0")]
  for p in [fn_get, fn_offset] do
    check "first match" p [["find", "project"]] [(2, "::find", "find"), (3, "::map", "project")]
  require fn_matches [(0, "::PT_LOAD"), (1, ".vaddr"), (1, "<="), (2, ".filesz"), (2, "::saturating_add")]
  decisions "segment" fn_matches 2 (fun b => [(0, bit (b 0)), (1, bit (b 1))])
    (fun b => b 0 && b 1) [(3, "_0 = move _9 < move _10", true), (7, "const false", false)] {} [0, 1]
  require fn_at [(0, ".offset"), (0, ".vaddr"), (0, "panic.-"), (0, "panic.+")]

open Control_bald_elf_replace_relr in
private def codec : IO Unit := do
  require fn_take [(0, "const 63u64 panic.* const 8u64"), (0, "::checked_add"),
    (3, "panic.>> const 1i32")]
  require fn_next [(2, "::trailing_zeros"), (3, "panic.- const 1u64"), (3, ".bits &"),
    (4, "const 8u64 panic.*")]
  require fn_read [(0, "::from_le_bytes"), (1, "& const 1u64"), (1, "!= const 0u64"),
    (10, "const 8u64"), (13, "bits: const 1u64")]
  decisions "bitmap or address" fn_read 1 (fun b => [(1, bit (b 0))])
    (fun b => b 0) [(2, "::as_mut", true), (10, "::checked_add", false)] {} [1]
  require fn_decode [(5, "::split_first"), (8, "Cursor}::read"), (11, ".base"),
    (12, "panic.* const 8usize"), (12, "::with_capacity"), (13, "::push")]
  sequences "word" fn_decode 2 (fun b => [(17, arm (b 0) "Some" "None"), (23, residual (b 1))])
    (fun b => if b 0 then ["read"] ++ (if b 1 then [] else ["bitmap"]) else ["done"])
    [(18, "Some", "done"), (21, "Cursor}::read", "read"), (24, "::into_iter", "bitmap")]
    { entry := 16, stop := [26] } [17, 23]
  sequences "site" fn_decode 1 (fun b => [(27, arm (b 0) "Some" "None")])
    (fun b => if b 0 then ["push"] else ["next word"])
    [(29, "::push", "push"), (16, "::next", "next word")]
    { entry := 26, stop := [16], iteration := true } [27]
  sequences "record or finish" fn_edit 3
    (fun b => [(10, arm (b 0) "Some" "None"), (38, arm (b 1) "Some" "*"), (12, arm (b 2) "Ok" "Err")])
    (fun b => if b 0 then ["route", if b 1 then "push" else "undo"]
      else ["finish", if b 2 then "publish" else "undo"])
    [(37, "::route", "route"), (39, "::push", "push"), (41, "::truncate", "undo"),
     (11, "::finish", "finish"), (13, "::publish", "publish"), (21, "::truncate", "undo")]
    { entry := 9, iteration := true } [10, 38, 12]
  require fn_finish [(1, "WordSize::Eight"), (1, "::encode"), (3, "panic.* const 8usize")]
  require fn_publish [(0, ".tags.address"), (0, "::vaddr"), (4, ".tags.size"),
    (4, "::used"), (8, "::offset"), (9, ".bytes")]
  check "publish" fn_publish [["address", "size", "table"]]
    [(3, "::put", "address"), (7, "::put", "size"), (9, "::put", "table")]
  decisions "table present" fn_rewrite 1 (fun b => [(4, arm (b 0) "Some" "*")])
    (fun b => b 0) [(7, "Table}::rewrite", true), (50, "::without_table", false)]
    { entry := 4, stop := [7, 50] } [4]

open Control_bald_elf_replace_stage Control_bald_elf_replace_tables in
private def replacement : IO Unit := do
  require fn_eqTags [(0, "::vaddr"), (1, "::used"), (2, "::eq")]
  require fn_sparse [(8, ".rela_dyn"), (8, "::DT_RELA)"), (11, "::DT_RELASZ"),
    (17, "::span"), (22, "::relative_count"), (29, "move _87 > move _88"),
    (31, "const 1usize panic.<< const 12i32"), (31, "move _90 > move _94")]
  decisions "relative count and suffix limit" fn_sparse 2
    (fun b => [(29, bit (b 0)), (31, bit (b 1))]) (fun b => !(b 0 || b 1))
    [(33, "None", false), (34, "::into_iter", true)] { entry := 29, stop := [33, 34] } [29, 31]
  require fn_readRow [(0, "::SIZE"), (0, "Rela}::read")]
  require fn_goes [(1, "::is_none_or")]
  require fn_goneOffset [(0, ".offset")]
  require fn_isRelative [(0, ".kind"), (0, "==")]
  require fn_sparse [(36, "::filter"), (37, "::collect"), (39, "::partition"),
    (42, "panic.-"), (43, "panic.+"), (45, "::min"), (48, "::zip"),
    (53, "RangeFrom"), (55, "::enumerate"), (60, "::rev"), (62, "RangeFrom"),
    (117, "panic.+"), (71, "start: const 0usize, end: const 0usize"), (76, "panic.*")]
  require fn_donor [(1, "::binary_search"), (2, "::is_err")]
  require fn_live [(0, "move _5 < move _6")]
  require fn_keep [(0, ".offset"), (1, "~(move _4)")]
  require fn_writeSlot [(0, "::offset"), (1, "panic.*"), (1, "panic.+"), (1, "::encode"), (3, "::put")]
  require fn_writeTail [(0, "::encode")]
  for (entry, pc, put, done) in [(51,52,119,53), (58,59,117,60)] do
    sequences "zip and append" fn_sparse 1 (fun b => [(pc, arm (b 0) "Some" "None")])
      (fun b => if b 0 then ["put"] else [])
      [(put, "::call_mut", "put")] { entry, stop := [done], iteration := true } [pc]
  sequences "fill from tail" fn_sparse 3
    (fun b => [(68, arm (b 0) "Some" "None"), (101, residual (b 1)), (104, residual (b 2))])
    (fun b => if !b 0 then ["suffix"] else if b 1 then ["next"]
      else ["next", "read"] ++ if b 2 then [] else ["put"])
    [(69, "::filter_map", "suffix"), (99, "::next", "next"), (102, "::call", "read"),
     (105, "::call_mut", "put")] { entry := 67, stop := [69], iteration := true } [68,101,104]
  check "staged writes precede admission" fn_sparse [["merge", "resolvers last", "encode", "write", "capacity"]]
    [(71, "::splice", "merge"), (74, "::resolvers_last", "resolvers last"), (79, "::collect", "encode"), (81, "::put", "write"),
     (82, "::with_used", "capacity")] [] { entry := 69 }
  sequences "caller fallback" fn_update 2
    (fun b => [(19, bit (b 0)), (24, arm (b 0 && b 1) "Some" "*")])
    (fun b => (if b 0 then ["attempt"] else []) ++ if b 0 && b 1 then ["accept"] else ["undo"])
    [(21, "::in_place", "attempt"), (25, "::used", "accept"), (157, "::truncate", "undo")]
    { entry := 19, stop := [25, 157] } [19, 24]
  require fn_update [(282, "elf_replace_rela::whole"), (288, "::new"), (309, "::prefix")]
  -- The stages of a full link's sorter, for the image's own symbols.
  require fn_stage [(5, ".kind"), (5, "== const 1044u32"), (7, ".kind"), (7, ".relative"),
    (9, ".irelative"), (13, "!= const 0u32"), (14, "::defines_ifunc")]
  require fn_resolversLast [(0, "::sort_by_key")]
  decisions "record stage" fn_stage 5
    (fun b => [(7, bit (b 0)), (9, bit (b 1)), (11, bit (b 2)), (13, bit (b 3)), (15, bit (b 4))])
    (fun b => if b 0 then 0 else if b 1 || b 2 then 3 else if b 3 && b 4 then 2 else 1)
    [(8, "::Relative", 0), (12, "::Irelative", 3), (16, "::Ifunc", 2), (19, "::Ordinary", 1)]
    { entry := 7 } [7, 9, 11, 13, 15]
  check "stable partition" fn_order [["sort", "search"]]
    [(0, "::sort_by_key", "sort"), (1, "::partition_point", "search")]
  require fn_key [(0, ".kind"), (0, "!=")]
  require fn_member [(0, ".kind"), (0, "==")]
  require fn_prefix [(0, ".split"), (0, "RangeTo")]

def main : IO Unit := do
  reader
  codec
  replacement
  IO.println "Checked ELF scan, decode, rollback, sparse transfers and stable ordering in production."
