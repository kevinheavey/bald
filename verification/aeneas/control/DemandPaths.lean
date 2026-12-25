import Decision
import DemandCache
import Control_bald_elf_replace_plan_definitions
import Operands
import Control_bald_elf_replace_image
import Control_bald_elf_replace_plan
import Control_bald_elf_replace
import Control_bald_elf_replace_index
import Control_bald_elf_replace_inputs_tables

open Aeneas.Control Observe

open Control_bald_elf_replace_inputs_tables in
private def users : IO Unit := do
  require fn_named [(0,"::lookup"),(1,"::named")]
  require fn_users [(0,".incomplete"),(0,"::is_some"),(3,"::lookup"),(4,"::unreadable"),
    (5,"::is_empty"),(10,"::next"),(15,"::sort_unstable_by_key"),(19,"Option::Some"),
    (36,"::name_hash"),(37,"::named"),(40,"::next"),(43,"::index"),(44,"::name"),
    (44,".symtab"),(44,".strtab"),(47,".member.recorded"),(49,"::as_slice"),
    (50,"::eq"),(52,"copy _33"),(53,".member.data"),(54,"move _58")]
  decisions "readable tables" fn_users 2
    (fun b => [(1,bit (b 0)),(6,bit (b 1))]) (fun b => !b 0 && b 1)
    [(7,"::default",true),(70,"Option::None",false)] {stop := [7,70]} [1,6]
  sequences "exact reader" fn_users 2
    (fun b => [(46,"Continue"),(48,arm (b 0) "Some" "*"),(51,bit (b 1))])
    (fun b => if b 0 && b 1 then [true] else [])
    [(54,"::insert",true)] {entry := 43,stop := [40]} [48,51]
  check "unreadable name" fn_users [[true]] [(62,"::from_residual",true)] []
    {entry := 43,stop := [40,62],choices := [[(46,"Break")]]}
  check "next hash hit" fn_users [[true],[]] [(43,"::index",true)] []
    {entry := 40,stop := [43,10]}

open Control_bald_elf_replace_index in
private def index : IO Unit := do
  require fn_named [(0,"::get_or_init"),(1,"::matching"),(2,"::map")]
  require fn_index [(3,"::sum"),(4,"::current_num_threads"),(5,"== const 1usize"),
    (7,"::len"),(8,"<= const 1usize"),(28,"const 0u128"),(38,"::zip"),(45,"u128")]
  decisions "serial index storage" fn_index 2
    (fun b => [(5,bit (b 0)),(8,bit (b 1))]) (fun b => b 0 || b 1)
    [(10,"::with_capacity<u128>",true),(28,"::from_elem_global<u128>",false)]
    {stop := [10,28]} [5,8]
  -- Follow one table and the exit from each loop. Both paths sort the completed index.
  decisions "serial index fill" fn_index 1
    (fun b => [(17,arm (b 0) "Some" "None")]) (fun b => b 0)
    [(24,"::extend",true),(45,"::sort_unstable",false)]
    {entry := 16,stop := [25,45]} [17]
  sequences "parallel index fill" fn_index 1
    (fun b => [(35,arm (b 0) "Some" "None")])
    (fun b => if b 0 then ["split","save"] else ["fill","sort"])
    [(60,"::split_at_mut","split"),(61,"::push","save"),(40,"::for_each","fill"),
     (45,"::sort_unstable","sort")] {entry := 34,stop := [62,45]} [35]

-- The name, section, value and size must be taken from the same row.
-- "present" and edited sections use different insertions.
private def provided (t : Aeneas.Control.Data.Table) : Bool :=
  let map := "std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}"
  let ty := "()<usize, u64, (bool, bool, u8), u64>"
  let put := fun pc dst borrow name bytes pair value flags size slot =>
    writes t [
      (pc,borrow,.other "&two-phase-mut _21"),
      (pc,bytes,.other "&(*_52) with_metadata(read _52.metadata)"),
      (pc,name,.call "alloc::slice::{[T]}::to_vec" [.move bytes .other]),
      (pc+1,slot,.use (.copy "_45" .usize)),(pc+1,value,.use (.copy "(*_33).value" .u64)),
      (pc+4,size,.use (.copy "(*_33).size" .u64)),
      (pc+4,pair,.construct ty none [.move slot .usize,.move value .u64,.move flags .other,.move size .u64]),
      (pc+4,dst,.call (map ++ "::insert") [.move borrow .other,.move name .other,.move pair .other])]
  writes t [
    (49,"_32",.use (.copy "(_29 as variant core::option::Option::Some)._0.0" .usize)),
    (49,"_33",.use (.copy "(_29 as variant core::option::Option::Some)._0.1" .other)),
    (59,"_46",.use (.copy "(*_33).shndx" .u32)),(59,"_45",.cast .usize (.move "_46" .u32)),
    (64,"_53",.other "&(*_9)"),(64,"_54",.use (.copy "_32" .usize)),
    (64,"_52",.call "bald_elf_replace_object::{bald_elf_replace_object::Object<'a>}::symbol_name"
      [.move "_53" .other,.move "_54" .usize])] &&
  put 73 "_72" "_73" "_74" "_75" "_76" "_78" "_79" "_88" "_77" &&
  put 250 "_299" "_300" "_301" "_302" "_303" "_305" "_306" "_315" "_304"

private def definition (t : Aeneas.Control.Data.Table) : Bool :=
  writes t [
    (2,"_24",.use (.move "_4.defined" .other)),(47,"_595",.use (.move "_24" .other)),
    (48,"_596",.use (.move "_594" .other)),(49,"_599",.other "&mut _596"),
    (127,"_600",.use (.move "(_597 as variant core::option::Option::Some)._0.0" .other)),
    (127,"_606",.use (.copy "(_597 as variant core::option::Option::Some)._0.1.3" .u64)),
    (153,"_672",.use (.copy "_653.address" .u64)),(153,"_668",.use (.copy "_671.0" .u64)),
    (153,"_676",.other "&two-phase-mut _593"),(153,"_677",.use (.move "_600" .other)),
    (153,"_679",.use (.copy "_668" .u64)),(153,"_682",.use (.copy "_606" .u64)),
    (153,"_675",.call "std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::insert"
      [.move "_676" .other,.move "_677" .other,.move "_678" .other]),
    (54,"_688",.other "&two-phase-mut (*_8).defined"),(54,"_689",.use (.move "_593" .other))] &&
  fieldArgs t 153 "_678" "bald_elf_replace_copies::entry::Pinned" ==
    some [.move "_679" .u64,.move "_680" .u64,.move "_681" .bool,.move "_682" .u64,
          .move "_683" .bool,.move "_684" .other,.move "_686" .bool]

open Control_bald_elf_replace_plan in
private def publish : IO Unit := do
  rejectChanges Control_bald_elf_replace_plan_definitions.data_fn_provided provided [
    (77,"_88",.use (.copy "(*_33).value" .u64)),(254,"_315",.use (.copy "(*_33).value" .u64)),
    (64,"_54",.use (.copy "_45" .usize))]
  require fn_layout [(46,"::default"),(47,"::into_iter"),(49,"::next"),(54,"::push"),
    (128,"::get"),(129,"::copied"),(130,"::flatten"),(145,"::publish"),(153,"::insert")]
  sequences "placed definition" fn_layout 2
    (fun b => [(50,arm (b 0) "Some" "None"),(131,arm (b 1) "Some" "*")])
    (fun b => if b 0 then (if b 1 then [1,2] else []) else [3])
    [(145,"::publish",1),(153,"::insert",2),(54,"::push",3)]
    {entry := 50,stop := [49,54]} [50,131]
  rejectChanges data_fn_layout definition [
    (153,"_682",.use (.copy "_669" .u64)),(153,"_682",.use (.copy "_668" .u64)),
    (153,"_677",.use (.move "_600.0" .other))]

open Control_bald_elf_replace_image in
private def previous : IO Unit := do
  require fn_globals [(7,"::symbols<"),(14,".tags"),(14,"::get_or_init"),
    (43,"::next"),(47,".looked"),(63,".pinned"),(66,".value"),
    (69,"::entry"),(70,"::and_modify"),(71,"::or_insert")]
  sequences "old size hits" fn_globals 1
    (fun b => [(44,arm (b 0) "Some" "None")])
    (fun b => if b 0 then [1,2,3] else [4])
    [(69,"::entry",1),(70,"::and_modify",2),(71,"::or_insert",3),(47,"::with",4)]
    {entry := 44,stop := [43,47]} [44]
  let some (.construct closure none []) := Aeneas.Control.Data.at? data_fn_globals 70 "_102"
    | throw (IO.userError "missing duplicate handler")
  let some (id,_) := programs[2]? | throw (IO.userError "missing global symbol closure")
  let stem := (closure.splitOn "}<'").headD "" ++ "}"
  unless Observe.callsOnce stem id do
    throw (IO.userError "changed global symbol handler")
  let option := "core::option::Option<bald_elf_replace_elf::Symbol>"
  let duplicate := fun t => writes t [
    (0,"_3",.use (.move "_2.0" .other)),(0,"_4",.construct option (some 0) []),
    (0,"(*_3)",.use (.move "_4" .other))]
  rejectChanges data_fn_ambiguous duplicate [(0,"_4",.construct option (some 1) [.move "_96" .other])]

open Control_bald_elf_replace in
private def sizes : IO Unit := do
  require fn_patchX86 [(0,"Machine::X86_64")]
  require fn_applyX86 [(0,"Machine::X86_64")]
  require fn_sizeRows [(1,"::iter"),(2,"::flatten"),(3,"::filter")]
  require fn_planPatch [(182,"patch::{promoted_const#2}"),(182,"::eq"),
    (184,"&_303.10"),(184,"&(*_179)"),(185,"::map"),(186,"::collect"),
    (187,"::globals"),(188,"::new"),(189,"::call"),(190,"::into_iter"),
    (192,"::next"),(194,"::is_empty"),(200,"Movement::Addresses"),
    (201,"Refused::Moves"),(229,"&_303"),(289,"&_303"),(295,"&_303")]
  require fn_applyFields [(493,"apply::apply::{promoted_const}"),(493,"::eq"),
    (500,"Result::Err"),(503,"&(*_287)")]
  let some (some block) := fn_applyFields[495]? | throw (IO.userError "missing SIZE arms")
  unless block.exit == .switch (.value "copy (*_287).kind") [("32u32",496),("33u32",496)] (some 497) do
    throw (IO.userError "SIZE relocation switch changed")
  decisions "first SIZE" fn_applyFields 2
    (fun b => [(492,bit (b 0)),(494,"true"),(495,arm (b 1) "32u32" "*"),
      (498,bit (b 1))]) (fun b => !b 0 && b 1)
    [(500,"Result::Err",true),(503,"::call",false)] {entry := 492,stop := [500,503]} [492,494,498]
  sequences "resize loop" fn_planPatch 2
    (fun b => [(193,arm (b 0) "Some" "None"),(214,bit (b 1))])
    (fun b => if b 0 then (if b 1 then [1] else []) else [2])
    [(216,"::push",1),(194,"::is_empty",2)]
    {entry := 192, stop := [194,216,220]} [193,214]
  decisions "resize refusal" fn_planPatch 1 (fun b => [(195,bit (b 0))]) (fun b => !b 0)
    [(202,"Result::Err",true),(229,"::call",false)] {entry := 194,stop := [202,229]} [195]

-- Filter complete normal traces at the sole successful return assignment.
-- A size scan may contain arbitrarily many iterations. Emit only the
-- loop entry and finish, so an arbitrary iteration count adds no state.
open Control_bald_elf_replace in
private def successful : IO Unit := do
  let events : List (Site Nat) := [(181,".size_relocations",0),(187,"::globals",1),
    (194,"::is_empty",2),(200,"Movement::Addresses",3),(229,"::call",4),
    (262,"::resolve",5),(289,"::call",6),(295,"::apply",7),(450,"Result::Ok",8)]
  for flag in [false,true] do
    let r : Region := {choices := [[(181,bit flag),(183,"true")]]}
    validate fn_planPatch r events []
    let some traces := words fn_planPatch r events [] | throw (IO.userError "planner trace incomplete")
    let ok := traces.filter (·.contains 8)
    let expected := if flag then [0,1,2,4,5,6,7,8] else [0,4,5,6,7,8]
    unless same ok [expected] do throw (IO.userError s!"planner success paths {repr ok}")

def main : IO Unit := do
  users
  index
  publish
  previous
  sizes
  successful
  IO.println "Checked the x86-64 SIZE guards, reader lookup and movement paths."
