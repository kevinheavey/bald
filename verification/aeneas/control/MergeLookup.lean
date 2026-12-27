import ByteCases
import Decision
import Control_bald_layout_bin_chunks
import Control_bald_layout_bin_classify

/-! Placement calls, default aliases and the section type of a mixed run.
FoldedNames.folded_exact and OutputLookup.compatible_exact cover classification and compatibility. -/
open Observe Aeneas.Control.Data
open Control_bald_layout_bin_chunks Control_bald_layout_bin_classify

namespace MergeLookup

def kinds (t : Table) := writes t [
  (1,"_8",.binary .ne (.move "_9" .u32) (.move "_10" .u32)),
  (2,"_11",.use (.copy "(*_1).lld" .bool)),
  (3,"(*_4)",.use (.read "bald_elf_types::SHT_PROGBITS" .u32)),
  (4,"_12",.binary .eq (.move "_13" .u32) (.read "bald_elf_types::SHT_NOBITS" .u32)),
  (5,"(*_4)",.use (.move "_14" .u32))]

def verify : IO Unit := do
  require fn_pack [(12,"::classify"),(28,"::place<")]
  require fn_placeSection [(0,"::first_run"),(3,"::choose_run"),(5,"::fill"),(7,"::continue_run"),(9,"::fill")]
  require fn_fill [(5,"::merge_type"),(6,"::reserve")]
  require fn_firstRun [(0,"::find<"),(4,"::find_default")]
  sequences "default output lookup" fn_byName 4
    (fun b => [(1,Observe.bit (b 0)),(3,Observe.bit (b 1)),(8,residual (!b 2)),
      (9,arm (b 3) "Some" "*")])
    (fun b => if !b 0 then [] else if !b 1 then [2] else if !b 2 then [2,6]
      else if b 3 then [2,6,10,11,14] else [2,6,14])
    [(2,"::default_statement",2),(6,"::position",6),(10,"::rank_key",10),
      (11,"::insert",11),(14,"::Some",14)] {} [1,3,8,9]
  sequences "merge section type" fn_mergeType 3
    (fun b => [(1,Observe.bit (b 0)),(2,Observe.bit (b 1)),(4,Observe.bit (b 2))])
    (fun b => if !b 0 then [] else if b 1 then [3] else if b 2 then [5] else [])
    [(3,"SHT_PROGBITS",3),(5,"(*_4) =",5)] {} [1,2,4]
  rejectChanges data_fn_mergeType kinds [(3,"(*_4)",.use (.read "bald_elf_types::SHT_NOBITS" .u32))]
  IO.println "Placement calls, default aliases and type merging checked"

end MergeLookup

def main := MergeLookup.verify
