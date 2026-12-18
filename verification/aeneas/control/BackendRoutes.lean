import Decision
import Operands
import DynBackendMir
import Control_bald_reloc
import Control_bald_reloc_scan
import Control_bald_output_dyn_relocs
import Control_bald_output_dyn_records

/-! Bind the site predicates to their callers. A bit stands for a lookup,
flag test or predicate result. Repeated reads share a bit. The arch and
flavor cases use the same predicates as the functional proofs. -/
open Observe Aeneas.Control.Data Relr.Dynamic Relr.Dynamic.Backend
open Control_bald_reloc Control_bald_reloc_scan
open Control_bald_output_dyn_relocs Control_bald_output_dyn_records

namespace BackendRoutes
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def mask (t : Table) (n : Int) :=
  writes t [(0,"_0",.binary (.shl .panic) (.int .u8 1) (.int .i32 n))]

theorem flags :
    mask data_fn_interposable 0 && mask data_fn_relax 1 && mask data_fn_moves 2 &&
    mask data_fn_dynamicBit 3 && mask data_fn_ifuncBit 4 && mask data_fn_noText 7 &&
    writes data_fn_v1 [(0,"_1",.construct "bald_elf_types::Arch" (some 11) [])] := by
  decide +kernel

def packing (t : Table) := writes t [
  (0,"_8",.use (.copy "_4.1" .u64)), (0,"_9",.use (.copy "_5.0" .u64)),
  (0,"_10",.use (.copy "_5.1" .u64)), (3,"_18",.use (.copy "_10" .u64)),
  (6,"_19",.use (.copy "_6" .bool)), (9,"_25",.use (.copy "_8" .u64)),
  (9,"_27",.use (.copy "_9" .u64)), (9,"_28",.use (.copy "_10" .u64)),
  (9,"_26",.binary .or (.move "_27" .u64) (.move "_28" .u64)),
  (9,"_23",.call "bald_reloc::relr_input_packable"
    [.move "_24" .other,.move "_25" .u64,.move "_26" .u64])]

theorem inputs :
    packing data_fn_route &&
    writes data_fn_inputAlignment [
      (0,"_4",.use (.copy "(*_1).script_input_policy" .other)),
      (0,"_3",.call "bald_output_section_bits::{bald_output_section_bits::ScriptInputPolicy}::subalign"
        [.move "_4" .other]),
      (1,"_5",.use (.copy "_2" .u64)),
      (1,"_0",.call "core::option::{core::option::Option<T>}::unwrap_or"
        [.move "_3" .other,.move "_5" .u64])] &&
    writes data_fn_inputPackable [
      (0,"_4",.call "bald_reloc::relr_input_alignment" [.move "_5" .other,.move "_6" .u64]),
      (1,"_0",.call "bald_reloc::relr_packable" [.move "_4" .u64,.move "_7" .u64])] := by
  decide +kernel

theorem joins :
    writes data_fn_base [
      (47,"_66",.use (.copy "_20" .bool)), (73,"_31",.not (.move "_91" .bool)),
      (99,"_31",.not (.move "_114" .bool)), (101,"_116",.use (.copy "_31" .bool))] &&
    writes data_fn_irel [
      (17,"_32",.not (.move "_50" .bool)), (32,"_56",.not (.move "_62" .bool))] &&
    writes data_fn_symbolicWord [
      (31,"_55",.use (.bool true)), (32,"_55",.use (.bool false)),
      (39,"_69",.binary .and (.move "_70" .u8) (.read "bald_reloc_scan::GF_NOTEXT_WORD" .u8)),
      (39,"_27",.binary .ne (.move "_69" .u8) (.int .u8 0))] := by
  decide +kernel

private def tag (a : Wire.Arch) (extra := false) :=
  match a with
  | .X86_64 => "X86_64" | .X86 => "X86" | .Ppc64V1 => "Ppc64V1"
  | .Sparc64 => arm extra "Sparc64" "*"
  | .Ppc32 => arm extra "Ppc32" "*"
  | _ => "*"

def eligible (a : Wire.Arch) : IO Unit := do
  let u := bit (Mir.is_arm a)
  let v := bit (Mir.is_aarch64 a)
  let w := bit (Mir.is_riscv a)
  let x := bit (Mir.is_ppc64 a)
  check "resolver architecture" fn_base [[Mir.resolverArch a]]
    [(21,"const true",true),(23,"const true",true),(24,"const false",false)] []
    {entry := 9, stop := [25], choices := [[(10,u),(13,v),(16,w),(19,x),(22,tag a)]]}
  let extra := tag a true
  check "other PIE targets" fn_pie [[extra != "*"]]
    [(254,"const true",true),(255,"const false",false)] []
    {entry := 253, stop := [256], choices := [[(253,extra)]]}
  decisions "PIE site" fn_pie 5
    (fun b => [(96,bit (b 0)),(217,bit (b 1)),(226,arm (b 2) "Some" "*"),(234,bit (b 3)),
      (242,u),(245,v),(248,w),(251,x),(253,extra),(256,bit (extra != "*")),(258,arm (b 4) "Some" "*")])
    (fun b => Mir.piePath (b 0) (b 1) (b 2) (b 3) (Mir.eligible a) (b 4))
    [(97,".sym",.base),(218,"::sym",.localTLS),(227,"::Some",.symbolic),
     (235,"::sym",.tp),(259,"::Some",.irel),(16,"::next",.skip)]
    {entry := 96, stop := [97,218,227,235,259,16]}
    ([96,217,226,234] ++ if Mir.eligible a then [258] else [])

def global (a : Wire.Arch) : IO Unit := do
  let power := a == .Ppc64 || a == .Ppc64Be
  let alt := if a == .Ppc64 then "Ppc64" else arm power "Ppc64Be" "*"
  check "PowerPC v2" fn_base [[power]]
    [(42,"const true",true),(43,"const false",false)] []
    {entry := 41, stop := [44], choices := [[(41,alt)]]}
  decisions "global exclusion" fn_base 7
    (fun b => [(31,bit (b 0)),(33,bit (a == .Ppc64V1)),(35,bit (b 1)),
      (39,bit (b 2)),(41,alt),(44,bit power),(45,bit (b 3)),(47,bit (b 4)),
      (48,bit (b 5)),(50,bit (b 6))])
    (fun b => Mir.rejectGlobal a (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6))
    [(52,"const false",true),(57,"GF_BASE_REL",false)] {entry := 31, stop := [52,57]}
    ([31,33,39,44,47,48,50] ++ (if power then [45] else []) ++ (if a == .Ppc64V1 then [35] else []))

def select : IO Unit := do
  require fn_route [(0,"::typed_relative_site"),(3,"::unaligned_dynamic_word"),(7,"::relr_word_site")]
  decisions "relative representation" fn_route 5
    (fun b => [(1,bit (b 0)),(4,bit (b 1)),(6,bit (b 2)),(8,bit (b 3)),(10,bit (b 4))])
    (fun b => Mir.route (b 0) (b 1) (b 2) (b 3) (b 4))
    [(2,"::Typed",.typed),(5,"::Unaligned",.unaligned),(11,"::Packed",.packed),
     (14,"::Ordinary",.ordinary)] {} [1,4,6,8,10]
  rejectChanges data_fn_route packing [
    (9,"_26",.binary .and (.move "_27" .u64) (.move "_28" .u64)),
    (9,"_25",.use (.copy "_9" .u64))]
  require fn_base [(4,"::tp_word"),(9,"::is_arm"),(12,"::is_aarch64"),(15,"::is_riscv"),
    (18,"::is_ppc64"),(31,"GF_IFUNC"),(34,"::is_some_and"),(45,"GF_RELAXABLE"),
    (66,"::absolute_assigned"),(72,"::loader_type_site"),(95,"::is_undef"),(98,"::is_abs")]
  require fn_pie [(95,"::base_relative_site"),(216,"::module_tls_word"),(225,"::symbolic_word_gidx"),
    (233,"::tp_word"),(257,"::irelative_site")]
  for a in Wire.all do
    eligible a
    global a
  decisions "fixed executable" fn_fixed 7
    (fun b => [(32,bit (b 0)),(33,bit (b 1)),(35,bit (b 2)),(37,bit (b 3)),
      (39,arm (b 4) "Some" "*"),(115,arm (b 5) "Some" "*"),(118,bit (b 6))])
    (fun b => Mir.fixedPath (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6))
    [(40,"::Some",.irel),(120,"::from_usize_unchecked",.symbolic),(13,"::next",.skip)]
    {entry := 32, stop := [40,120,13]} [32,33,35,37,39,115,118]

def base : IO Unit := do
  for preserve in [false,true] do
    decisions "global base" fn_base 5
      (fun b => [(57,bit (b 0)),(58,bit (b 1)),(60,bit (b 2)),(63,bit (b 3)),
        (67,bit (b 4)),(70,bit (!b 2))])
      (fun b => Mir.baseGlobal (b 0) (b 1) (b 2) (b 3) (b 4) preserve)
      [(71,"const true",true),(73,"~(move _91)",!preserve),(77,"const false",false)]
      {entry := 57, stop := [78]} ([57,58,63,67] ++ if preserve then [70] else [60])
  decisions "local exclusion" fn_base 5
    (fun b => [(80,bit (b 0)),(81,bit (b 1)),(82,bit (b 2)),(84,bit (b 3)),(87,bit (b 4))])
    (fun b => Mir.rejectLocal (b 0) (b 1) (b 2) (b 3) (b 4))
    [(89,"const false",true),(95,"::is_undef",false)] {entry := 80, stop := [89,95]}
    [80,81,82,84,87]
  -- At the two lookups, plug in each possible rejection or base decision.
  -- Rejection returns immediately. A false base decision tries the GOT.
  for n in List.range 64 do
    let b := n.testBit
    let g := !b 0 && (b 1 || b 5)
    let l := !b 2 && ((!b 3 && !b 4) || b 5)
    decisions "base dispatch" fn_base 3
      (fun v => [(2,bit (!v 0)),(5,bit (v 1)),(8,"false"),(27,bit (v 2))])
      (fun v => Mir.useBase (v 0) (v 1) (v 2) (b 0) (b 1) (b 2) (b 3) (b 4) (b 5))
      [(7,"const false",false),(28,".file",g),(79,"::sym_type",l)]
      {entry := 2, stop := [7,28,79]}
      ((if g || l then [2,5] else []) ++ if g != l then [27] else [])
  for got in [false,true] do
    decisions "base or GOT" fn_base 1 (fun b => [(101,bit (b 0))]) (fun b => b 0 || got)
      [(102,"const true",true),(103,"::got_address_site",got)] {entry := 101} (if got then [] else [101])
  for abs in [false,true] do
    decisions "local base" fn_base 1 (fun b => [(96,bit (b 0))]) (fun b => !b 0 && !abs)
      [(97,"const false",false),(99,"~(move _114)",!abs)]
      {entry := 95, stop := [101]} (if abs then [] else [96])

def resolvers : IO Unit := do
  for canonical in [false,true] do
    decisions "global IRELATIVE" fn_irel 6
      (fun b => [(8,bit (b 0)),(9,bit (b 1)),(10,bit (b 2)),(12,bit (b 3)),
        (13,bit (b 4)),(14,bit (b 5))])
      (fun b => Mir.ifuncGlobal (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) canonical)
      [(17,"~(move _50)",!canonical),(23,"const false",false)]
      {entry := 8, stop := [24]} (if canonical then [] else [8,9,10,12,13,14])
    decisions "local IRELATIVE" fn_irel 2
      (fun b => [(27,bit (b 0)),(29,bit (b 1))])
      (fun b => Mir.ifuncLocal (b 0) (b 1) canonical)
      [(32,"~(move _62)",!canonical),(34,"const false",false)]
      {entry := 27, stop := [35]} (if canonical then [] else [27,29])
  decisions "weak undefined" fn_symbolicWord 1
    (fun b => [(30,arm (b 0) "WeakUndef" "*")]) (· 0)
    [(31,"const true",true),(32,"const false",false)] {entry := 30, stop := [33]} [30]
  for noText in [false,true] do
    decisions "symbolic word" fn_symbolicWord 12
      (fun b => [(1,bit (b 0)),(4,bit (b 1)),(10,bit (b 2)),(13,bit (b 3)),(16,bit (b 4)),
        (18,bit (b 5)),(19,bit (b 6)),(20,bit (b 7)),(27,bit (b 8)),(30,arm (b 9) "WeakUndef" "*"),
        (33,bit (b 9)),(35,bit (b 10)),(36,bit (b 11))])
      (fun b => Mir.symbolicWord (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
        (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) noText)
      [(6,"::None",false),(25,"const true",true),(37,"const true",true),
       (39,"GF_NOTEXT_WORD",noText),(43,"const false",false)]
      {entry := 1, stop := [45,47]}
      ([1,4,10,13,16,18,19,20,27,33,35] ++ if noText then [] else [36])

def slots : IO Unit := do
  require fn_tls [(60,"::got_target_dynsym"),(121,"::got_target_dynsym"),
    (162,"::own_module_dynamic"),(186,"::own_module_dynamic"),(215,"::got_target_dynsym")]
  decisions "TP slot" fn_tls 2
    (fun b => [(61,arm (b 0) "Some" "*"),(80,bit (b 1))])
    (fun b => Mir.tpSlot (b 0) (b 1))
    [(62,"::Some",true),(81,"::got_target_value",true),(34,"::next",false)]
    {entry := 61, stop := [62,81,34]} [61,80]
  decisions "DTP slot" fn_tls 1 (fun b => [(216,arm (b 0) "Some" "*")])
    (fun b => Mir.dtpSlot (b 0)) [(217,"::Some",true),(34,"::next",false)]
    {entry := 216, stop := [217,34]} [216]
  decisions "TLS pair" fn_tls 3
    (fun b => [(122,arm (b 0) "Some" "*"),(161,bit (b 1)),(163,bit (b 2))])
    (fun b => Mir.indexSlots (b 0) (b 1) (b 2))
    [(123,"::Some",2),(164,"::Rela",1),(34,"::next",0)]
    {entry := 122, stop := [123,164,34]} [122,161,163]
  decisions "TLS LD" fn_tls 2
    (fun b => [(185,bit (b 0)),(187,bit (b 1))])
    (fun b => Mir.ldSlot (b 0) (b 1))
    [(188,"::r_dtpmod",true),(34,"::next",false)]
    {entry := 185, stop := [188,34]} [185,187]
  decisions "plain descriptor" fn_tls 1 (fun b => [(252,arm (b 0) "TlsDesc" "*")])
    (· 0) [(253,"const true",true),(254,"const false",false)] {entry := 252,stop := [255]} [252]
  decisions "descriptor" fn_tls 3
    (fun b => [(251,bit (b 0)),(252,arm (b 1) "TlsDesc" "*"),(255,bit (b 1)),(257,bit (b 2))])
    (fun b => Mir.descSlot (b 0) (b 1) (b 2))
    [(261,"::got_target_dynsym",true),(34,"::next",false)]
    {entry := 251, stop := [261,34]} [251,255,257]

end BackendRoutes

def main : IO Unit := do
  BackendRoutes.select
  BackendRoutes.base
  BackendRoutes.resolvers
  BackendRoutes.slots
  IO.println "Checked base, symbolic and IFUNC routing, all 21 targets and TLS slot decisions."
