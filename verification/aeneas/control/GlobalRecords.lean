import Decision
import GlobalRecordInputs

/-! Check the compiled global record collector from paired mutable
chunks through the per-symbol callback and the error join. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_layout_assign_symbols
namespace GlobalRecords

private def tests (p : Program) (xs : List (Nat × Test)) : IO Unit := do
  for (pc,test) in xs do
    let some (some block) := p[pc]? | throw (IO.userError s!"missing bb{pc}")
    let .switch actual .. := block.exit | throw (IO.userError s!"missing switch at bb{pc}")
    unless actual == test do throw (IO.userError s!"unexpected test at bb{pc}")

def checkFlow : IO Unit := do
  tests fn_collect [(14,.variant "_55")]
  sequences "global collection" fn_collect 1 (fun b => [(14,arm (b 0) "Some" "*")])
    (fun b => ["run","capacity","slice","expect","length","globals","values","zip","enumerate",
      "map","collect","join",if b 0 then "error" else "records"])
    [(0,"::max","run"),(2,"::len","capacity"),(3,"::get_mut","slice"),(4,"::expect","expect"),
     (5,"::len","length"),(7,"::chunks_mut","globals"),(8,"::chunks_mut","values"),
     (9,"::zip","zip"),(10,"::enumerate","enumerate"),(11,"::map","map"),
     (12,"::collect","collect"),(13,"::into_inner","join"),(15,"::Err","error"),(26,"::Ok","records")]
    {} [14]
  tests fn_chunk [(0,.value "move _11"),(7,.variant "_18"),(14,.variant "_38"),(21,.variant "_58")]
  sequences "paired slices" fn_chunk 1
    (fun b => [(0,bit (b 0)),(7,"None"),(14,"None"),(21,"None")])
    (fun b => ["base"] ++ (if b 0 then ["objects","symbols","placements"] else []) ++
      ["length","values","length","indices"])
    [(0,"_7 =","base"),(6,"::next","objects"),(13,"::next","symbols"),(20,"::next","placements"),
     (29,"::len","length"),(30,"::index_mut","values"),(31,"::len","length"),(32,"::map","indices")]
    {} [0]
  for (pc,call,next) in [(7,27,8),(14,25,15),(21,23,22)] do
    sequences "chunk prefetch" fn_chunk 1 (fun b => [(pc,arm (b 0) "Some" "None")])
      (fun b => if b 0 then ["prefetch","next"] else [])
      [(call,"::call","prefetch"),(pc-1,"::next","next")]
      {entry := pc, stop := [pc-1,next]} [pc]
  tests fn_index [(0,.value "move _4"),(2,.variant "_5"),(7,.variant "_22"),(12,.variant "_39"),
    (17,.value "move _56"),(20,.variant "_63")]
  sequences "global assignment" fn_index 6
    (fun b => [(0,bit (b 0)),(2,arm (b 1) "Some" "*"),(7,arm (b 2) "Some" "*"),
      (12,arm (b 3) "Some" "*"),(17,bit (b 4)),(20,arm (b 5) "Ok" "Err")])
    (fun b =>
      (if b 0 then ["object"] ++ (if b 1 then ["fetch"] else []) ++
        ["symbol"] ++ (if b 2 then ["fetch"] else []) ++ ["placement"] ++
        (if b 3 then ["fetch"] else []) else []) ++ ["swept"] ++
      (if b 4 then ["skip"] else ["resolve"] ++ (if b 5 then ["record"] else ["error","empty"])))
    [(1,"::get","object"),(3,"::call","fetch"),(6,"::get","symbol"),(8,"::call","fetch"),
     (11,"::get","placement"),(13,"::call","fetch"),(16,"::call","swept"),(18,"::None","skip"),
     (19,"::call","resolve"),(21,"_0 =","record"),(23,"::with","error"),(24,"::None","empty")]
    {} [0,2,7,12,17,20]
  check "run boundary" fn_boundary [["product","clamp"]]
    [(0,"::saturating_mul","product"),(1,"::min","clamp")]
  check "swept bitmap" fn_swept [["word","test"]] [(0,"::get","word"),(1,"::is_some_and","test")]
  check "swept bit" fn_bit [["bit","nonzero"]] [(0,"::bitand","bit"),(1,"_0 =","nonzero")]
  check "save error" fn_error [["some","store"]] [(0,"::Some","some"),(2,"(*_3) =","store")]

def checkInputs : IO Unit := do
  rejectChanges data_fn_collect collector [
    (0,"_8",.use (.move "_2.1" .other)),(0,"_11",.use (.int .usize 1)),
    (0,"_10",.call "core::cmp::impls::{impl core::cmp::Ord for usize}::min"
      [.move "_11" .usize,.read "bald_layout_assign_symbols::MINIMUM_RECORD_RUN" .usize]),
    (2,"_19",.other "&(*_9) with_metadata(read _9.metadata)"),
    (3,"_17",.construct "core::ops::range::RangeTo<usize>" none [.move "_4" .usize]),
    (7,"_34",.use (.copy "_4" .usize)),(8,"_38",.use (.copy "_4" .usize)),
    (9,"_30",.call "rayon::iter::IndexedParallelIterator::zip" [.move "_35" .other,.move "_31" .other]),
    (11,"_43",.other "&_4"),(11,"_47",.other "&_6"),(12,"_53",.other "&_22"),
    (12,"_50",.use (.move "_6" .other)),(12,"_54",.other "&_10"),(26,"_59",.use (.move "_39" .other))]
  rejectChanges data_fn_chunk chunk [
    (0,"_6",.use (.move "_3.1.0" .other)),(0,"_4",.use (.int .usize 0)),
    (0,"_10",.binary (.add .panic) (.copy "_8" .usize) (.copy "_9" .usize)),
    (29,"_74",.other "&mut (*_5) with_metadata(read _5.metadata)"),
    (30,"_75",.construct "core::ops::range::RangeTo<usize>" none [.move "_9" .usize]),
    (31,"_80",.use (.copy "_82.1" .other)),
    (32,"_87",.construct "core::ops::range::Range<usize>" none [.int .usize 1,.move "_88" .usize])]
  rejectChanges data_fn_index index [
    (16,"_61",.use (.int .usize 0)),(16,"_62",.binary (.sub .panic) (.copy "_60" .usize) (.copy "_61" .usize)),
    (19,"_67",.use (.int .usize 0)),(19,"_68",.use (.int .usize 0)),
    (19,"_73",.use (.copy "_66" .usize)),(19,"_76",.use (.copy "_66" .usize)),
    (19,"_75",.other "&mut (*(*_1)._1)[copy _76]"),
    (21,"_0",.construct "core::option::Option<T>" (some 0) []),
    (23,"_80",.other "&(*(*_1)._5)")]
  rejectChanges data_fn_boundary boundary [
    (0,"_6",.use (.copy "(*(*_1)._1)" .usize)),(1,"_7",.use (.copy "(*(*_1)._0)" .usize))]
  rejectChanges data_fn_error saveError [(2,"(*_3)",.construct "core::option::Option<anyhow::Error>" (some 0) [])]
  rejectChanges data_fn_swept bitmap [(0,"_7",.use (.int .usize 0)),(1,"_9",.other "&_6")]
  rejectChanges data_fn_bit testBit [(0,"_8",.use (.int .usize 0)),
    (1,"_0",.binary .eq (.move "_4" .u64) (.int .u64 0))]
  rejectChanges data_fn_minimum (fun t => sizes t data_fn_swept data_fn_bit == some (1024,64))
    [(0,"_0",.use (.int .usize 1))]
  rejectChanges data_fn_swept (fun t => sizes data_fn_minimum t data_fn_bit == some (1024,64))
    [(0,"_6",.binary (.div .panic) (.move "_7" .usize) (.int .usize 32))]
  rejectChanges data_fn_bit (fun t => sizes data_fn_minimum data_fn_swept t == some (1024,64))
    [(0,"_7",.binary (.rem .panic) (.move "_8" .usize) (.int .usize 32))]

end GlobalRecords

def main : IO Unit := do
  GlobalRecords.checkFlow
  GlobalRecords.checkInputs
  IO.println "Checked paired global chunks, assignment inputs, bitmap tests and the error join."
