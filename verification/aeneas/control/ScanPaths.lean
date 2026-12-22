import Decision
import BooleanChanges
import DeferredSites
import Operands
import DynBackendMir
import DynScanMir
import Control_bald_reloc_scan_loop
import Control_bald_reloc_scan_dispatch
import Control_bald_output_dyn_relocs
import Control_bald_layout_dyn_inputs
import Control_bald_elf_types
import Control_bald_elf_arm
import Control_bald_elf_ppc64
import Control_bald_elf_ppc32
import Control_bald_elf_loongarch
import Control_bald_elf_sh4
import Control_bald_elf_s390x
import Control_bald_elf_sparc64

/-! Check the scanner and synthetic writers on normal paths, with explicit
results for calls into the architecture hooks, lookup tables and fallible IO. -/
open Observe Aeneas.Control.Data Relr.Dynamic Relr.Dynamic.Wire Relr.Dynamic.Scan
open Control_bald_reloc_scan_loop Control_bald_reloc_scan_dispatch
open Control_bald_layout_shape Control_bald_layout_dyn_inputs Control_bald_output_dyn_relocs

namespace ScanPaths
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

-- M68k uses a test-only name. DynBackendRefines checks its real classifier.
private def code (a : Arch) := match a with
  | .X86_64 => some Control_bald_elf_types.data_fn_got64
  | .X86 => some Control_bald_elf_types.data_fn_got32
  | .Aarch64 | .Aarch64Be => some Control_bald_elf_types.data_fn_aarch64Got
  | .Riscv32 | .Riscv32Be | .Riscv64 | .Riscv64Be => some Control_bald_elf_types.data_fn_riscvGot
  | .Arm | .ArmBe => some Control_bald_elf_arm.data_fn_got
  | .Sh4 | .Sh4Be => some Control_bald_elf_sh4.data_fn_got
  | .S390x => some Control_bald_elf_s390x.data_fn_got
  | .LoongArch32 | .LoongArch64 => some Control_bald_elf_loongarch.data_fn_got
  | .Ppc64 | .Ppc64Be | .Ppc64V1 => some Control_bald_elf_ppc64.data_fn_got
  | .Ppc32 => some Control_bald_elf_ppc32.data_fn_got
  | .Sparc64 => some Control_bald_elf_sparc64.data_fn_got
  | .M68k => none

theorem gotCodes : Wire.all.all fun a => match code a with
    | some t => writes t [(0,"_0",.use (.int .u32 (Scan.Mir.gotCode a)))]
    | none => a == .M68k := by decide +kernel

-- Unloaded input words remain unallocated even in a loaded output.
def allocation (t : Table) := writes t [
  (8,"_24",.use (.copy "_20" .usize)),
  (8,"_22",.call "bald_layout_placement::{bald_layout_placement::ScanTargets<'a>}::get"
    [.move "_23" .other,.move "_24" .usize]),
  (9,"_21",.call "core::option::{core::option::Option<T>}::unwrap" [.move "_22" .other]),
  (36,"_46",.use (.copy "_21" .other)),
  (36,"_45",.call "bald_layout_placement::{bald_layout_placement::PlacementTarget}::output_index"
    [.move "_46" .other]),
  (37,"_44",.use (.copy "(*(*(*_2).common).section_flags)[copy _45]" .u64)),
  (37,"_48",.use (.copy "_20" .usize)),
  (37,"_47",.use (.copy "(*(*(*_2).obj).sections)[copy _48].sh_flags" .u64)),
  (37,"_43",.binary .and (.move "_44" .u64) (.move "_47" .u64)),
  (37,"_51",.use (.copy "_43" .u64)),
  (37,"_50",.binary .and (.move "_51" .u64) (.read "bald_elf_types::SHF_ALLOC" .u64)),
  (37,"_49",.binary .ne (.move "_50" .u64) (.int .u64 0)),
  (38,"_53",.use (.copy "_49" .bool)),(39,"_58",.use (.copy "_20" .usize))]

private theorem allocated (flags : Nat) : (flags &&& 2 != 0) = flags.testBit 1 := by
  have mask : flags &&& 2 = if flags.testBit 1 then 2 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have two : Nat.testBit 2 i = decide (1 = i) := Nat.testBit_two_pow (n := 1)
    by_cases same : 1 = i
    · subst i
      cases bit : flags.testBit 1 <;> simp [bit,two]
    · split <;> simp [two,same]
  rw [mask]
  cases flags.testBit 1 <;> rfl

theorem both_allocated (input output : Nat) :
    ((output &&& input) &&& 2 != 0) = ((output &&& 2 != 0) && (input &&& 2 != 0)) := by
  simp only [allocated,Nat.testBit_and]

theorem inputs :
    writes data_fn_gather [
      (41,"_59",.use (.copy "_7.prepare.binding.lld" .bool)),
      (41,"_58",.construct "()<bool, bool>" none [.move "_59" .bool,.move "_60" .bool]),
      (41,"_56",.use (.copy "_58.0" .bool)), (41,"_63",.use (.copy "_56" .bool)),
      (47,"_66",.use (.copy "_56" .bool)), (53,"_69",.use (.copy "_56" .bool))] &&
    allocation data_fn_sections &&
    writes data_fn_relocs [
      (29,"_63",.use (.copy "_5" .bool)), (65,"_110",.use (.copy "_5" .bool)),
      (70,"_119",.use (.copy "_5" .bool))] &&
    writes data_fn_collect [(0,"_1",.construct "bald_reloc_scan_loop::Ifunc" (some 0) [])] &&
    writes data_fn_ppc32 [(0,"_1",.construct "bald_elf_types::Arch" (some 19) [])] &&
    writes data_fn_ppcV1 [(0,"_1",.construct "bald_elf_types::Arch" (some 11) [])] := by
  decide +kernel

def globalTest (t : Table) :=
  let mask := Rhs.binary .or (.read "bald_reloc_scan::GF_IFUNC" .u8)
    (.read "bald_reloc_scan::GF_INTERPOSABLE" .u8)
  writes t [(1,"_8",mask),(1,"_4",.binary .and (.move "_5" .u8) (.move "_8" .u8)),
    (1,"_9",mask),(1,"_0",.binary .eq (.move "_4" .u8) (.move "_9" .u8))]

theorem ifuncFlags : globalTest data_fn_globalIfunc := by decide +kernel

def scans : List (Site String) :=
  [(1,"x86_64"),(3,"aarch64"),(5,"riscv64::<false>"),(7,"i386"),(9,"riscv64::<true>"),
   (11,"sh4"),(13,"arm"),(15,"s390x"),(17,"loongarch64"),(19,"ppc64::<V2>"),
   (21,"ppc64::<V1>"),(23,"sparc64"),(25,"m68k"),(27,"ppc32"),(29,"ppc64::<V2Be>")].map
    fun (pc,n) => (pc,"::scan_file_" ++ ((n.splitOn "::").headD "") ++ "<",n)

def dispatch : IO Unit := do
  require fn_dispatch [(5,", false>("),(9,", true>("),(19,", bald_elf_ppc64::V2>"),
    (21,", bald_elf_ppc64::V1>"),(29,", bald_elf_ppc64::V2Be>")]
  require fn_gather [(43,"::is_arm"),(49,"::is_loongarch"),(54,"::is_aarch64")]
  rejectExchange fn_dispatch 0 "X32" "X86" [[Scan.Mir.scanner .X86_64]] scans
    {choices := [[(0,"X32")]]}
  for a in Wire.all do
    let name := ((reprStr a).splitOn ".").getLast?.getD ""
    let target := arm (a == .X86_64) "X86" "X86_64"
    rejectExchange fn_dispatch 0 name target [[Scan.Mir.scanner a]] scans {choices := [[(0,name)]]}
    decisions "flavor reservation" fn_gather 1
      (fun b => [(41,bit (b 0)),(44,bit (Backend.Mir.is_arm a)),(47,bit (b 0)),
        (50,bit (Backend.Mir.is_loongarch a)),(53,bit (b 0)),(55,bit (Backend.Mir.is_aarch64 a))])
      (fun b => Scan.Mir.reserve a (b 0))
      [(45,"const 3u64",3),(51,"const 1u64",1),(56,"const 0u64",0),(59,"::got_reserved",Scan.Mir.reserved a)]
      {entry := 41,stop := [61]}
      (match a with | .Arm => [41,44] | .LoongArch32 => [47,50] | .Aarch64 => [53,55] | _ => [])

-- A consumed call records the section and relocation offset independently
-- of whether the same global is also retained as a dynamic import.
def deferredSite (t : Table) := writes t [
  (9,"_19",.binary .and (.move "_20" .u8) (.read "bald_reloc_scan::GF_DYNAMIC" .u8)),
  (9,"_18",.binary .ne (.move "_19" .u8) (.int .u8 0)),
  (10,"_24",.other "&two-phase-mut (*_4).relaxed_imports"),
  (10,"_25",.use (.copy "_12" .other)),
  (10,"_23",.call "alloc::vec::{alloc::vec::Vec<T>}::push" [.move "_24" .other,.move "_25" .other]),
  (13,"_30",.use (.copy "_12" .other)),
  (19,"_34",.other "&two-phase-mut (*_4).consumed_deferred"),
  (20,"_32",.other "&two-phase-mut (*(*_33))"),
  (20,"_36",.use (.copy "_2" .usize)),
  (20,"_37",.use (.copy "_11.r_offset" .u64)),
  (20,"_35",.construct "()<usize, u64>" none [.move "_36" .usize,.move "_37" .u64]),
  (20,"_31",.call "alloc::vec::{alloc::vec::Vec<T>}::push" [.move "_32" .other,.move "_35" .other])]

def nonallocInputs (t : Table) := writes t [
  (351,"_704",.use (.copy "_7.prepare.gc_sections" .bool)),
  (364,"_728",.use (.copy "_721" .bool)),
  (365,"_730",.other "&_711"),
  (365,"_729",.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_730" .other]),
  (368,"_739",.other "&_711"),
  (369,"_741",.use (.copy "_56" .bool)),
  (369,"_740",.not (.move "_741" .bool)),
  (369,"_731",.call "bald_layout_dyn_inputs::nonalloc::referenced"
    [.move "_732" .other,.move "_733" .other,.move "_734" .other,.move "_735" .other,
     .move "_736" .other,.move "_740" .bool]),
  (370,"_743",.other "&two-phase-mut _634"),
  (370,"_744",.use (.move "_731" .other)),
  (370,"_742",.call "alloc::vec::{impl core::iter::traits::collect::Extend<T> for alloc::vec::Vec<T>}::extend"
    [.move "_743" .other,.move "_744" .other])]

def sections : IO Unit := do
  require fn_dropped [(0,"::DROPPED")]
  require fn_merged [(0,"::MERGE_SEC")]
  require fn_ehFrame [(0,"::EH_FRAME_SEC")]
  require fn_sections [(8,"::get"),(9,"::unwrap"),(10,"::{promoted_const#2}"),
    (13,"::{promoted_const#1}"),(17,"::{promoted_const}"),(37,"::DEBUG")]
  rejectChanges data_fn_sections allocation [
    (37,"_43",.binary .or (.move "_44" .u64) (.move "_47" .u64)),
    (37,"_48",.use (.copy "_45" .usize)),(37,"_51",.use (.copy "_44" .u64)),
    (37,"_51",.use (.copy "_47" .u64))]
  decisions "section" fn_sections 6
    (fun b =>
      let output : Nat := if b 4 then 3 else 1
      let input : Nat := if b 5 then 6 else 4
      [(11,bit (b 0)),(14,bit (b 1)),(18,bit (b 2)),(37,bit (b 3)),
       (38,bit ((output &&& input) &&& 2 != 0))])
    (fun b => Scan.Mir.sectionRoute (b 0) (b 1) (b 2) (b 3) (b 4 && b 5))
    [(5,"::next",0),(19,"::eh_frame",1),(39,"::relas_for",2)]
    {entry := 8,stop := [5,19,39]} [11,14,18,37,38]
  require fn_relocs [(6,"::sym"),(7,"::len"),(8," >= "),(28,"::DEBUG"),(30,"::absolute")]
  decisions "bad symbol" fn_relocs 2
    (fun b => [(5,bit (b 0)),(8,bit (b 1))]) (fun b => Scan.Mir.bad (b 0) (b 1))
    [(9,"::sym",true),(23,"::classify",false)] {entry := 5,stop := [9,23]} [5,8]
  sequences "remember absolute" fn_relocs 3
    (fun b => [(28,bit (b 0)),(29,bit (b 1)),(31,bit (b 2))])
    (fun b => if Scan.Mir.remember (b 0) (b 1) (b 2) then [true] else [])
    [(33,"::push",true)] {entry := 28,stop := [36]} [28,29,31]
  require fn_note [(6,"::global"),(9,"GF_DYNAMIC"),(10,".relaxed_imports"),
    (13,".resolution).globals"),(19,".consumed_deferred"),(19,"::get_or_insert_with")]
  sequences "note consumed" fn_note 3
    (fun b => [(7,arm (b 0) "Some" "*"),(9,bit (b 1)),
      (15,arm (b 2) "DeferredUndef" "*"),(18,bit (b 2))])
    (fun b =>
      (if Scan.Mir.note (b 0) (b 1) then ["import"] else []) ++
      (if Scan.Mir.noteDeferred (b 0) (b 2) then ["deferred"] else []))
    [(10,"::push","import"),(20,"::push","deferred")]
    {entry := 6,stop := [2]} [7,9,18]
  decisions "deferred definition" fn_note 1
    (fun b => [(15,arm (b 0) "DeferredUndef" "*")]) (· 0)
    [(16,"const true",true),(17,"const false",false)] {entry := 15,stop := [18]} [15]
  rejectChanges data_fn_note deferredSite [
    (20,"_36",.use (.int .usize 0)), (20,"_37",.use (.int .u64 0))]
  require fn_settle [(8,"::lookup_idx"),(35,"Definition::WeakUndef"),(80,"Option::Some")]
  decisions "deferred settlement" fn_settle 1
    (fun b => [(12,arm (b 0) "DeferredUndef" "*")]) (· 0)
    [(13,"const true",true),(14,"const false",false)] {entry := 12,stop := [15]} [12]
  sequences "start collecting deferred references" fn_settle 2
    (fun b => [(9,arm (b 0) "Some" "*"),(12,arm (b 1) "DeferredUndef" "*"),(15,bit (b 1))])
    (fun b => if b 0 && b 1 then [true] else [])
    [(16,"::default",true)] {entry := 8,stop := [17,95,97]} [9,15]
  reverseBranches bool_fn_settle DeferredSites.record [81,83]
  reverseBranches bool_fn_settle DeferredSites.report [24]
  rejectChanges data_fn_settle DeferredSites.operands [
    (50,"_56",.use (.int .usize 0)),(82,"_115",.use (.int .usize 0)),
    (82,"_116",.use (.int .u64 0)),(85,"_120",.use (.int .usize 0)),
    (85,"_121",.use (.int .usize 0)),(85,"_122",.use (.int .u64 0)),
    (85,"_117",.call "bald_undefined_references::{bald_undefined_references::Locations}::push"
      [.move "_118" .other,.move "_119" .other,.int .usize 0]),
    (35,"_153",.construct "bald_resolve_types::Definition" (some 0) [])]
  require fn_gather [(363,"::any"),(365,"::is_empty")]
  sequences "non-allocated imports" fn_gather 3
    (fun b => [(351,bit (b 0)),(364,bit (b 1)),(366,bit (b 2))])
    (fun b => if b 0 && b 1 && !b 2 then ["find","extend"] else [])
    [(369,"::nonalloc::referenced","find"),(370,"::extend","extend")]
    {entry := 351,stop := [384]} [351,364,366]
  rejectChanges data_fn_gather nonallocInputs [
    (351,"_704",.use (.bool true)),(369,"_740",.use (.move "_741" .bool))]

def collect : IO Unit := do
  require fn_relocs [(38,"const IFUNCS"),(39,"::collect_ifunc"),(45,"EM_PPC64"),(46,"const 2u32"),
    (48,"GF_RELAXABLE"),(50,"::absolute"),(53,"::is_some_and"),(61,"::IFUNC"),(62,"::eq"),
    (68,"::ifunc_target"),(71,".lld"),(72,".pic"),(73,"::absolute"),(75,"::direct_ifunc_word")]
  rejectChanges data_fn_globalIfunc globalTest [
    (1,"_0",.binary .ne (.move "_4" .u8) (.move "_9" .u8))]
  let direct := ["3u16","40u16","62u16","243u16"]
  for label in direct ++ ["*"] do
    check "direct machine set" fn_relocs [[label != "*"]]
      [(42,"const true",true),(43,"const false",false)] []
      {entry := 41,stop := [44],choices := [[(41,label)]]}
  decisions "collect IFUNC" fn_relocs 8
    (fun b => [(38,bit (b 0)),(40,bit (b 1)),(41,arm (b 2) "3u16" "*"),(44,bit (b 2)),
      (45,bit (b 3)),(46,bit (b 4)),(48,bit (b 5)),(51,bit (b 6)),(54,bit (b 7))])
    (fun b => Scan.Mir.collect (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7))
    [(61,"::IFUNC",true),(185,"::scan",false)]
    {entry := 38,stop := [61,185]} [38,40,44,45,46,48,51,54]
  sequences "IFUNC target" fn_relocs 8
    (fun b => [(61,arm (b 0) "Collect" "CollectAllocated"),(63,bit (b 0)),(65,bit (b 1)),
      (69,arm (b 2) "Some" "*"),(70,bit (b 1)),(71,bit (b 3)),(72,bit (b 4)),
      (74,bit (b 5)),(77,residual (b 7)),(78,bit (b 6))])
    (fun b =>
      if b 1 && b 2 && !b 3 && b 4 && b 5 && b 7 then ["error"]
      else if Scan.Mir.push (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) then ["push"] else [])
    [(83,"::from_residual","error"),(96,"::push","push")]
    {entry := 61,stop := [83,96,170,171]} [63,65,69,70,71,72,74,77,78]
  rejectExchange fn_relocs 61 "Collect" "Refuse" [[true]]
    [(62,"::eq",true),(172,"::gidx",false)] {entry := 61,stop := [62,172],choices := [[(61,"Collect")]]}

def direct : IO Unit := do
  require fn_direct [(0,".r_addend"),(0,"const 0i64"),(4,".e_flags"),(4,"const 2u32"),
    (10,"::section_bytes"),(14,".r_offset"),(16,"::checked_add"),(16,"const 4usize"),(17,"::and_then")]
  require fn_zeros [(0,"[const 0u8; 4usize]")]
  require fn_preemptible [(0,"::contains")]
  require fn_wordSlice [(0,"::Range")]
  let sites : List (Site Bool) :=
    [(1,"const false",false),(3,"const true",true),(5,"const true",true),
     (8,"::is_some_and",false),(18,"::eq",false),(33,"const false",false)]
  rejectExchange fn_direct 2 "62u16" "21u16" [[true]] sites
    {entry := 2,choices := [[(2,"62u16"),(4,"false")]]}
  for m in [3,40,20,21,62,243,183] do
    let key := if m == 183 then "*" else s!"{m}u16"
    for preemptible in [false,true] do
      for zero in [false,true] do
        decisions "direct IFUNC word" fn_direct 3
          (fun b => [(0,bit (b 0)),(2,key),(4,bit (b 1)),(12,residual (b 2))])
          (fun b => if !(b 0) && (m == 3 || m == 40) && b 2 then none
                    else some (Scan.Mir.direct m (b 0) (b 1) preemptible zero))
          [(1,"const false",some false),(3,"const true",some true),(5,"const true",some true),
           (8,"::is_some_and",some preemptible),(18,"::eq",some zero),
           (20,"::from_residual",none),(33,"const false",some false)] {}
          (match m with | 21 => [0,4] | 3 | 40 => [0,12] | 62 | 243 => [0] | _ => [])

def synthetic : IO Unit := do
  require fn_imports [(123,"::Addr"),(125,"::is_some"),(129,"::AuthAddr"),
    (130,"::is_some"),(18,"::address_entry"),(21,"::contains")]
  decisions "imported GOT" fn_imports 3
    (fun b => [(124,arm (b 0) "Some" "None"),(126,bit (b 1)),(131,bit (b 2))])
    (fun b => Scan.Mir.importRoute (b 0) (b 1) (b 2))
    [(2,"::next",0),(149,"::call_mut",1),(141,"::Err",2)]
    {entry := 122,stop := [2,149,141]} [124,126,131]
  decisions "address entry" fn_imports 1 (fun b => [(14,arm (b 0) "AddrAt" "*")]) (· 0)
    [(15,"const true",true),(16,"const false",false)] {entry := 14,stop := [17]} [14]
  sequences "imported symbol with addend" fn_imports 4
    (fun b => [(14,arm (b 0) "AddrAt" "*"),(17,bit (b 0)),(19,arm (b 1) "Some" "*"),
      (20,arm (b 2) "Global" "*"),(22,bit (b 3))])
    (fun b => if Scan.Mir.special (b 0) (b 1) (b 2) (b 3) then [true] else [])
    [(23,"::call_mut",true)] {entry := 14,stop := [10,23]} [17,19,20,22]
  require fn_inDyn [(0,".in_rela_dyn")]
  require fn_ifunc [(0,"::is_empty"),(3,"::filter"),(36,"::{promoted_const#3}"),
    (39,"::{promoted_const#2}"),(41,"::is_empty"),(53,"::address_entry"),
    (56,"::ifunc_got_resolver"),(60,"::is_some_and")]
  require fn_imported [(0,"::contains")]
  sequences "IFUNC descriptors" fn_ifunc 2
    (fun b => [(1,bit (b 0)),(4,arm (b 1) "Some" "*")])
    (fun b => if Scan.Mir.descriptors (b 0) (b 1) then [true] else [])
    [(5,".igot",true)] {stop := [5,36]} [1,4]
  sequences "extra GOT" fn_ifunc 3
    (fun b => [(37,bit (b 0)),(40,bit (b 1)),(42,bit (b 2))])
    (fun b => if Scan.Mir.extra (b 0) (b 1) (b 2) then [true] else [])
    [(45,"::eq",true)] {entry := 36,stop := [45,115]} [37,40,42]
  decisions "import exclusion" fn_ifunc 2
    (fun b => [(58,arm (b 0) "Global" "*"),(61,bit (b 1))]) (fun b => b 0 && b 1)
    [(62,"const true",true),(64,"const false",false)] {entry := 58,stop := [65]} [58,61]
  sequences "IFUNC resolver" fn_ifunc 6
    (fun b => [(54,arm (b 0) "Some" "*"),(55,arm (b 1) "0i64" "*"),(57,bit (b 2)),
      (58,arm (b 3) "Global" "*"),(61,bit (b 4 && b 5)),(65,bit (b 3 && b 4 && b 5))])
    (fun b => if Scan.Mir.gotResolver (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) then [true] else [])
    [(66,"::get",true)] {entry := 53,stop := [66,108,109,110]} [54,55,57,65]

end ScanPaths

def main : IO Unit := do
  ScanPaths.dispatch
  ScanPaths.sections
  ScanPaths.collect
  ScanPaths.direct
  ScanPaths.synthetic
  IO.println "Checked 21 scanner targets, GOT codes and reservations, section, import, deferred TLS and IFUNC decisions."
