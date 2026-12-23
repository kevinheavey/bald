import ByteCases
import Decision
import DynMergeRust
import Control_bald_layout_bin_names
import Control_bald_layout_bin_chunks
import Control_bald_layout_bin_classify
import Control_bald_layout_section_init

/-! Keep the original section type except on the checked legacy-array
path. A default-script lookup may install an alias in the fast index. -/
open Observe Observe.Bytes Aeneas.Control.Data Relr.Dynamic.Merge
open Control_bald_layout_bin_names Control_bald_layout_bin_chunks
open Control_bald_layout_bin_classify Control_bald_layout_section_init

namespace MergeLookup

def legacy (t : Table) (pc : Nat) (name input kind : String) : Bool :=
  arrayAt t pc == some (str name) && arrayAt t (pc+2) == some (str input) &&
  match at? t (pc+2) "_13" with
  | some (.construct _ none [_, .read k .u32]) => k == "bald_elf_types::" ++ kind
  | _ => false

def kinds (t : Table) := writes t [
  (1,"_8",.binary .ne (.move "_9" .u32) (.move "_10" .u32)),
  (2,"_11",.use (.copy "(*_1).lld" .bool)),
  (3,"(*_4)",.use (.read "bald_elf_types::SHT_PROGBITS" .u32)),
  (4,"_12",.binary .eq (.move "_13" .u32) (.read "bald_elf_types::SHT_NOBITS" .u32)),
  (5,"(*_4)",.use (.move "_14" .u32))]

def fold (t : Table) := legacy t 4 ".init_array" ".ctors" "SHT_INIT_ARRAY" &&
  legacy t 7 ".fini_array" ".dtors" "SHT_FINI_ARRAY" && writes t [
    (0,"_8",.use (.copy "_4" .bool)),
    (1,"_9",.binary .ne (.move "_10" .u32) (.read "bald_elf_types::SHT_PROGBITS" .u32)),
    (3,"_30",.use (.int .usize 11)),
    (13,"_40",.use (.copy "_12" .u32))]

def verify : IO Unit := do
  require fn_pack [(12,"::classify"),(28,"::place<")]
  require fn_placeSection [(0,"::first_run"),(3,"::choose_run"),(5,"::fill"),(7,"::continue_run"),(9,"::fill")]
  require fn_fill [(5,"::merge_type"),(6,"::reserve")]
  require fn_firstRun [(0,"::find<"),(4,"::find_default")]
  sequences "fold legacy input" fn_classify 6
    (fun b => [(0,Observe.bit (b 0)),(1,Observe.bit (!b 1)),(3,Observe.bit (b 2)),
      (5,arm (b 3) "0i32" "*"),(8,arm (b 4) "0i32" "*"),(12,Observe.bit (b 5))])
    (fun b => if b 0 && b 1 && b 2 && (b 3 || b 4)
      then [if b 3 then 6 else 9,11,if b 5 then 13 else 14] else [])
    [(6,"SHT_INIT_ARRAY",6),(9,"SHT_FINI_ARRAY",9),(11,"::section_prefix",11),
     (13,"FoldedSection",13),(14,"copy _5",14)] {} [0,1,3,5,8,12]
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
  decisions "compatibility" fn_compatible 3
    (fun b => [(0,Observe.bit (b 0)),(1,Observe.bit (b 1)),(3,Observe.bit (b 2))])
    (fun b => if !b 0 then 8 else if b 1 then 2 else if b 2 then 4 else 5)
    [(2,"const true",2),(4,"SHT_NOBITS",4),(5,"const false",5),(8,"const false",8)] {} [0,1,3]
  rejectChanges data_fn_classify fold [(6,"_43",asArray (str ".dtors")),(9,"_47",asArray (str ".ctors"))]
  rejectChanges data_fn_mergeType kinds [(3,"(*_4)",.use (.read "bald_elf_types::SHT_NOBITS" .u32))]
  IO.println "Legacy array classification, default aliases, type merging and compatibility checked"

end MergeLookup

def main := MergeLookup.verify
