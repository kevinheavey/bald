import Control_bald_output_dyn_records
import Control_bald_got_types
import Decision
import Operands
import DynFlowMir

/-! The writer of TLS records: when it takes the fast path and what that checks, and one
round of the ordinary loop. -/
open Aeneas.Control.Data Control_bald_output_dyn_records Control_bald_got_types
open Relr.Dynamic Relr.Dynamic.Flow Observe
set_option maxRecDepth 8192

namespace FlowSlots

def strat : Path → String
  | .fast => "fast"
  | .ordinary => "ordinary"
  | .skip => "skip"
  | .sizeError => "size"
  | .offsetError => "offset"
  | .boundsError => "bounds"

def cfg (b : Bits) : Cfg := ⟨7,13,b 0,b 1,b 2,b 3,b 4⟩

def route : IO Unit := do
  decisions "local TLS module" fn_own 2
    (fun b => [(0,bit (b 0)), (2,bit (b 1)), (4,"false"), (7,"false"), (10,"false"), (14,"false")])
    (fun b => CfgMir.own {cfg b with shared := b 0, lld := b 1})
    [(1,"const true",true), (12,"const true",false), (16,"const false",true)] {} [0,2]
  let e : Entry := ⟨.tp,0,true,1,7,0,0,false,false⟩
  decisions "TLS strategy" fn_tls 3
    (fun b => [(1,bit (b 1)),(3,bit (b 0)),(5,"false"),(8,bit (b 2)),(32,"false")])
    (fun b =>
      let n := if b 2 then 64 else 63
      strat (CfgMir.route (cfg b) (b 1) 8 0 1536
        ((List.range n).map fun i => {e with slot := i*8})))
    [(2,"::Ok","skip"),(43,"::into_iter","ordinary"),(10,"::symbolic_tpoff","fast")]
    {stop := [11,44]} [1,3,8]
  decisions "fast result" fn_tls 2
    (fun b => [(12,residual (b 0)),(13,bit (b 1)),(32,"false")])
    (fun b => if b 0 then "error" else if b 1 then "done" else "ordinary")
    [(18,"::from_residual","error"),(15,"::Ok","done"),(43,"::into_iter","ordinary")]
    {entry := 11,stop := [44]} [12,13]
  decisions "number of this module" fn_tls 1 (fun b => [(32,bit (b 0))]) (· 0)
    [(33,"::own_module_dynamic",true),(35,"const false",false)] {entry := 32,stop := [36]} [32]
  decisions "ordinary iterator" fn_tls 1 (fun b => [(46,arm (b 0) "Some" "None")]) (· 0)
    [(47,"::Ok",false),(48,"::wrapping_add",true)] {entry := 46, stop := [49]} [46]
  decisions "TLS fast checks" fn_fast 4
    (fun b => [(1,arm (b 0) "Some" "*"), (7,residual (b 1)), (12,residual (b 2)), (17,residual (b 3))])
    (fun b => if !b 0 then "ordinary" else if b 1 then "size" else if b 2 then "offset"
      else if b 3 then "bounds" else "fast")
    [(75,"const false","ordinary"),(61,"::from_residual","size"),(48,"::from_residual","offset"),
     (36,"::from_residual","bounds"),(19,"::as_chunks_mut","fast")] {stop := [20]} [1,7,12,17]
  decisions "fast iterator" fn_fast 1 (fun b => [(24,arm (b 0) "Some" "None")]) (· 0)
    [(25,"const true",false),(31,"::copy_from_slice",true)] {entry := 24, stop := [23]} [24]

/-- One entry: `TlsRecords` in the catalog of small crates proves which relocations `records` returns. Each is written in turn, and an error ends the loop. -/
def round : IO Unit :=
  sequences "TLS entry" fn_tls 5
    (fun b => [(51,residual (b 0)),(53,arm (b 1) "Some" "*"),(56,residual (b 2)),(71,arm (b 3) "Some" "*"),(74,residual (b 4))])
    (fun b =>
      let rest := if b 3 then "second" :: (if b 4 then ["fail"] else ["next"]) else ["next"]
      "records" :: (if b 0 then ["fail"] else if b 1 then "first" :: (if b 2 then ["fail"] else rest) else rest))
    [(49,"::records","records"),(54,"::put","first"),(72,"::put","second"),(45,"::next","next"),
     (59,"::from_residual","fail"),(77,"::from_residual","fail"),(91,"::from_residual","fail")]
    {entry := 48, stop := [46,95]} [51]

/-- What `records` gets: the names and types of this link, and all entries from 64 on try the fast path. -/
def given (t : Table) := writes t [
    (8,"_12",.binary .ge (.move "_13" .usize) (.int .usize (64))),
    (32,"_38",.use (.copy "_3.shared" .bool)),
    (32,"_40",.use (.copy "_4.loader" .bool)),
    (33,"_41",.use (.copy "_3.arch" .other)),
    (33,"_42",.use (.copy "_3.lld" .bool)),
    (33,"_43",.use (.copy "_3.shared" .bool)),
    (33,"_44",.use (.copy "_3.pie" .bool)),
    (33,"_39",.call "bald_got_types::tls::own_module_dynamic" [(.move "_41" .other), (.move "_42" .bool), (.move "_43" .bool), (.move "_44" .bool)]),
    (35,"_39",.use (.bool false)),
    (36,"_45",.use (.copy "_3.tls_base" .u64)),
    (36,"_47",.use (.copy "_3.arch" .other)),
    (36,"_46",.call "bald_elf_arch_dynamic::dtv_bias" [(.move "_47" .other)]),
    (37,"_37",.construct "bald_got_types::words::Module" none [(.move "_38" .bool), (.move "_39" .bool), (.move "_45" .u64), (.int .u64 (0)), (.move "_46" .u64)]),
    (37,"_50",.use (.copy "_3.arch" .other)),
    (37,"_49",.call "bald_elf_arch_dynamic::r_tpoff64" [(.move "_50" .other)]),
    (38,"_52",.use (.copy "_3.arch" .other)),
    (38,"_51",.call "bald_elf_arch_dynamic::r_dtpmod" [(.move "_52" .other)]),
    (39,"_54",.use (.copy "_3.arch" .other)),
    (39,"_53",.call "bald_elf_arch_dynamic::r_dtpoff" [(.move "_54" .other)]),
    (40,"_56",.use (.copy "_3.arch" .other)),
    (40,"_55",.call "bald_elf_arch_dynamic::r_tlsdesc" [(.move "_56" .other)]),
    (41,"_48",.construct "bald_output_dyn_records::tls::Kinds" none [(.move "_49" .u32), (.move "_51" .u32), (.move "_53" .u32), (.move "_55" .u32)]),
    (41,"_58",.other "&_4.tlsdesc"),
    (41,"_57",.call "core::option::{core::option::Option<T>}::is_some" [(.move "_58" .other)]),
    (42,"_31",.construct "bald_output_dyn_records::tls::Slots<'143, '144, '145>" none [(.move "_32" .other), (.move "_33" .other), (.move "_34" .other), (.move "_35" .other), (.move "_36" .other), (.move "_37" .other), (.move "_48" .other), (.constant "const PLT"), (.move "_57" .bool)]),
    (42,"_60",.use (.copy "_3.arch" .other)),
    (42,"_59",.call "bald_elf_types::{bald_elf_types::Arch}::got_entry_size" [(.move "_60" .other)])]

/-- The first relocation is for the entry's address, and the second for the next word. -/
def placed (t : Table) := writes t [
    (48,"_67",.use (.copy "(*(_64 as variant core::option::Option::Some)._0).0" .other)),
    (48,"_68",.use (.copy "(*(_64 as variant core::option::Option::Some)._0).1" .u64)),
    (48,"_70",.use (.copy "_3.got_addr" .u64)),
    (48,"_71",.use (.copy "_68" .u64)),
    (48,"_69",.call "core::num::{u64}::wrapping_add" [(.move "_70" .u64), (.move "_71" .u64)]),
    (49,"_77",.other "&_31"),
    (49,"_78",.use (.copy "_67" .other)),
    (49,"_76",.call "bald_output_dyn_records::tls::{bald_output_dyn_records::tls::Slots<'_0, '_1, '_2>}::records" [(.move "_77" .other), (.move "_78" .other)]),
    (52,"_81",.use (.move "(_75 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)),
    (52,"_74",.use (.move "_81" .other)),
    (52,"_72",.use (.move "_74[const 0usize]" .other)),
    (52,"_73",.use (.move "_74[const 1usize]" .other)),
    (54,"_82",.use (.copy "(_72 as variant core::option::Option::Some)._0.info" .u64)),
    (54,"_83",.use (.copy "(_72 as variant core::option::Option::Some)._0.addend" .i64)),
    (54,"_90",.use (.copy "_69" .u64)),
    (54,"_91",.use (.copy "_82" .u64)),
    (54,"_92",.use (.copy "_83" .i64)),
    (54,"_89",.construct "bald_elf_abi::Rela" none [(.move "_90" .u64), (.move "_91" .u64), (.move "_92" .i64)]),
    (54,"_85",.call "bald_output_dyn_records::context::{bald_output_dyn_records::context::RelocationLayout<'_0, '_1>}::put" [(.move "_86" .other), (.move "_87" .other), (.move "_88" .other), (.move "_89" .other)]),
    (72,"_96",.use (.copy "(_73 as variant core::option::Option::Some)._0.info" .u64)),
    (72,"_97",.use (.copy "(_73 as variant core::option::Option::Some)._0.addend" .i64)),
    (72,"_105",.use (.copy "_69" .u64)),
    (72,"_106",.use (.copy "_59" .u64)),
    (72,"_107",.binary (.add .panic) (.copy "_105" .u64) (.copy "_106" .u64)),
    (72,"_104",.use (.move "_107" .u64)),
    (72,"_108",.use (.copy "_96" .u64)),
    (72,"_109",.use (.copy "_97" .i64)),
    (72,"_103",.construct "bald_elf_abi::Rela" none [(.move "_104" .u64), (.move "_108" .u64), (.move "_109" .i64)]),
    (72,"_99",.call "bald_output_dyn_records::context::{bald_output_dyn_records::context::RelocationLayout<'_0, '_1>}::put" [(.move "_100" .other), (.move "_101" .other), (.move "_102" .other), (.move "_103" .other)])]

theorem writer : given data_fn_tls && placed data_fn_tls := by decide +kernel

end FlowSlots

def main : IO Unit := do
  FlowSlots.route
  FlowSlots.round
  rejectChanges data_fn_tls FlowSlots.given [
    (8,"_12",.binary .ge (.move "_13" .usize) (.int .usize 65)), (38,"_51",.call "bald_elf_arch_dynamic::r_dtpoff" [.move "_52" .other])]
  rejectChanges data_fn_tls FlowSlots.placed [
    (72,"_106",.use (.int .u64 4)), (54,"_90",.use (.copy "_68" .u64))]
  IO.println "Checked the fast TLS path, the loop over the ordinary entries and the place of each relocation."
