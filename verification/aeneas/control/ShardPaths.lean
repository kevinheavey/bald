import ShardGuards
import BooleanChanges
import Decision

/-! Check the bitmap protocol in a probe and during growth. A back edge
closes one iteration. Growth has separate old-slot and new-slot loops. -/
open Aeneas.Control Aeneas.Control.Data Observe ShardGuards

private def lookup (p : Program) (entry : Nat) (store publish read : Site String) : IO Unit := do
  require p [(2,"&(*_1).occupied"),(3,"_15 = move _16 == const 0u64"),
    (3,"_16 = move _17 & move _22"),(3,"_22 = const 1u64 panic.<< move _23"),
    (5,"_25 = move _26 >= move _27")]
  sequences "probe" p 2 (fun b => [(3,bit (b 0)), (5,bit (b 1))])
    (fun b => if b 0 then (if b 1 then ["grow"] else ["write","publish"]) else ["read"])
    [(6,"::grow","grow"), store, publish, read]
    {entry := 2, iteration := true, stop := [entry]} [3,5]

private def grow (p : Program) (size next empty : Nat) (read : Site String)
    (start : Nat) (step store publish : Site String) : IO Unit := do
  require p [(size,"checked_mul"),(size,"const 2usize"),(size+4,"const 64usize"),
    (empty,"== const 0u64"),(start+1,"!= const 0u64")]
  sequences "old slots" p 2
    (fun b => [(next+1,arm (b 0) "Some" "None"),(empty,bit (b 1))])
    (fun b => if b 0 && !(b 1) then ["read"] else []) [read]
    {entry := next, iteration := true, stop := [start]} [next+1,empty]
  sequences "new slots" p 1 (fun b => [(start+1,bit (b 0))])
    (fun b => if b 0 then ["step"] else ["write","publish"]) [step,store,publish]
    {entry := start, iteration := true, stop := [next]} [start+1]

private def mutations (t : Table) (expected : List Definition) : IO Unit :=
  rejectChanges t (fun data => writes data expected)
    (expected.map fun (pc,dest,_) => (pc,dest,.other "changed operand"))

def main : IO Unit := do
  lookup Control_bald_layout_bin_merge_core.fn_lookup 18
    (13,"::write<","write") (15,"(*_64) = copy (*_64) | move _61","publish")
    (17,"::assume_init_ref<","read")
  lookup Control_bald_shard_exact.fn_lookup 22
    (15,"(*_54) = move _48","write") (17,"(*_60) = copy (*_60) | move _57","publish")
    (21,"::index<","read")
  grow Control_bald_layout_bin_merge_core.fn_grow 1 12 26
    (28,"::assume_init_ref<","read") 31 (33,"panic.+ const 1usize","step")
    (36,"::write<","write") (38,"(*_70) = copy (*_70) | move _67","publish")
  grow Control_bald_shard_exact.fn_grow 2 14 29
    (32,"core::mem::take<","read") 35 (37,"panic.+ const 1usize","step")
    (41,"(*_83) = move _82","write") (43,"(*_89) = copy (*_89) | move _86","publish")
  reverseBranches fast fastRegion [18,19,21,22,23]
  reverseBranches exactTable exactRegion [22,23,24,28]
  mutations fast.writes fastInputs
  mutations exactTable.writes exactInputs
  IO.println s!"Shard lookup and growth checked 19 reversed switches and {fastInputs.length + exactInputs.length} operand changes"
