import Decision
import Operands
import Control_bald_resolve_shards

/-! Check the actual caller around the translated key lookup. Its
conditional store is the only writer of each initialized byte. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_resolve_shards
namespace Occurrences

private def atomic (op : String) (args : List Arg) := Rhs.call
  ("core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::" ++ op) args

private def relaxed := Rhs.construct "core::sync::atomic::Ordering" (some 0) []

private def write (value : Nat) :=
  atomic "store" [.move "_27" .other,.int .u8 value,.move "_28" .other]

def initial (t : Table) := writes t [(0,"_0",atomic "new" [.int .u8 0])]

def update (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)),(0,"_4",.use (.move "_2.1" .usize)),
  (0,"_5",.use (.move "_2.2" .other)),(0,"_8",.use (.copy "_5.2" .usize)),
  (0,"_15",.use (.copy "_3" .other)),(0,"_16",.use (.copy "_4" .usize)),
  (0,"_17",.use (.copy "_8" .usize)),(0,"_18",.other "&(*(*_1)._1) with_metadata(read (*_1)._1.metadata)"),
  (0,"_19",.use (.copy "_9" .other)),
  (0,"_14",.call "bald_resolve_shards::occurrence_key"
    [.move "_15" .other,.move "_16" .usize,.move "_17" .usize,.move "_18" .other,.move "_19" .other]),
  (2,"_0",.use (.int .u32 0)),
  (3,"_20",.use (.copy "(_14 as variant core::option::Option::Some)._0.0" .other)),
  (3,"_21",.use (.copy "(_14 as variant core::option::Option::Some)._0.1" .u32)),
  (3,"_24",.other "&(*_20)"),(3,"_25",relaxed),
  (3,"_23",atomic "load" [.move "_24" .other,.move "_25" .other]),
  (4,"_22",.binary .eq (.move "_23" .u8) (.int .u8 0)),
  (5,"_27",.other "&(*_20)"),(5,"_28",relaxed),(5,"_26",write 1),
  (8,"_0",.use (.copy "_21" .u32))]

def checkMark : IO Unit := do
  check "empty byte" fn_empty [[0]] [(0,"::new",0)]
  sequences "key occurrence" fn_mark 2
    (fun b => [(1,arm (b 0) "Some" "None"),(4,bit (b 1))])
    (fun b => if b 0 then ["lookup","load"] ++ (if b 1 then ["store"] else []) ++ ["key"]
      else ["lookup","zero"])
    [(0,"::occurrence_key","lookup"),(2,"const 0u32","zero"),(3,"::load","load"),
      (5,"::store","store"),(8,"copy _21","key")] {} [1,4]
  rejectChanges data_fn_empty initial [(0,"_0",atomic "new" [.int .u8 1])]
  rejectChanges data_fn_mark update [
    (0,"_16",.use (.copy "_8" .usize)),(0,"_17",.use (.copy "_4" .usize)),
    (2,"_0",.use (.int .u32 1)),(4,"_22",.binary .eq (.move "_23" .u8) (.int .u8 1)),
    (5,"_27",.other "&(*_1)"),(5,"_26",write 0),(5,"_26",write 2),
    (8,"_0",.use (.int .u32 0))]

end Occurrences

def main : IO Unit := do
  Occurrences.checkMark
  IO.println "Checked occurrence lookup, conditional marking and the returned key."
