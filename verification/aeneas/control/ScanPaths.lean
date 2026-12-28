import Decision
import BooleanChanges
import DeferredSites
import Operands
import DynBackendMir
import DynScanMir
import Control_bald_reloc_scan_loop
import Control_bald_reloc_ifunc_address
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
  (0,"_9",.use (.copy "_4" .usize)),
  (0,"_7",.call "bald_layout_placement::{bald_layout_placement::ScanTargets<'a>}::get"
    [.move "_8" .other,.move "_9" .usize]),
  (1,"_6",.call "core::option::{core::option::Option<T>}::unwrap" [.move "_7" .other]),
  (13,"_27",.use (.copy "_6" .other)),
  (13,"_26",.call "bald_layout_placement::{bald_layout_placement::PlacementTarget}::output_index"
    [.move "_27" .other]),
  (14,"_25",.use (.copy "(*(*(*_2).common).section_flags)[copy _26]" .u64)),
  (14,"_29",.use (.copy "_4" .usize)),
  (14,"_28",.use (.copy "(*(*(*_2).obj).sections)[copy _29].sh_flags" .u64)),
  (14,"_24",.binary .and (.move "_25" .u64) (.move "_28" .u64)),
  (14,"_32",.use (.copy "_24" .u64)),
  (14,"_31",.binary .and (.move "_32" .u64) (.read "bald_elf_types::SHF_ALLOC" .u64)),
  (14,"_30",.binary .ne (.move "_31" .u64) (.int .u64 0)),
  (15,"_34",.use (.copy "_30" .bool)),(16,"_40",.use (.copy "_4" .usize))]

-- GNU ld's choice reads the file's machine and ABI, and is kept for words without an addend.
def directInputs (t : Table) := writes t [
  (0,"_5",.use (.copy "(*(*_1.cx).obj).e_machine" .u16)),(0,"_7",.use (.copy "(*(*_1.cx).obj).e_flags" .u32)),
  (0,"_6",.binary .and (.move "_7" .u32) (.int .u32 3)),
  (0,"_4",.construct "()<u16, u32>" none [.move "_5" .u16,.move "_6" .u32]),
  (0,"_2",.use (.copy "_4.0" .u16)),(0,"_3",.use (.copy "_4.1" .u32)),
  (0,"_11",.use (.copy "(*_1.rela).r_addend" .i64)),(0,"_10",.binary .eq (.move "_11" .i64) (.int .i64 0)),
  (1,"_12",.use (.copy "_2" .u16)),(1,"_13",.use (.copy "_3" .u32)),(1,"_14",.use (.copy "_8" .other)),
  (1,"_0",.call "bald_reloc_ifunc_address::gnu_direct_word"
    [.move "_12" .u16,.move "_13" .u32,.move "_14" .other,.move "_15" .other])]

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
    allocation data_fn_section && directInputs data_fn_direct &&
    writes data_fn_rows [
      (0,"_10",.use (.copy "(*(*(*_2).obj).sections)[copy _11].sh_flags" .u64)),
      (0,"_9",.binary .and (.move "_10" .u64) (.read "bald_elf_types::SHF_ALLOC" .u64)),
      (0,"_8",.binary .eq (.move "_9" .u64) (.int .u64 0)), (0,"_12",.use (.copy "_8" .bool)),
      (1,"_13",.use (.copy "(*(*_2).common).all_errors" .bool)), (2,"_20",.use (.copy "_5" .bool)),
      (2,"_21",.use (.copy "_8" .bool)), (7,"_39",.use (.copy "_5" .bool))] &&
    writes data_fn_checked [
      (0,"_9",.use (.copy "_4.0" .bool)), (0,"_10",.use (.copy "_4.1" .bool)), (8,"_24",.use (.copy "_10" .bool)),
      (26,"_56",.use (.copy "_9" .bool)), (31,"_72",.use (.copy "(*(*_2).common).all_errors" .bool))] &&
    writes data_fn_row [
      (2,"_23",.use (.copy "_5" .bool)), (8,"_28",.use (.copy "_5" .bool)),
      (17,"_48",.use (.copy "_5" .bool))] &&
    writes data_fn_reference [
      (0,"_8",.use (.copy "(*_3).alloc" .bool)), (26,"_33",.use (.bool true)), (27,"_33",.use (.copy "_8" .bool)),
      (37,"_33",.use (.bool false)), (38,"_51",.use (.copy "_33" .bool)), (45,"_75",.use (.copy "_8" .bool))] &&
    writes data_fn_collected [
      (0,"_4",.use (.copy "(*_1).alloc" .bool)), (5,"_17",.use (.copy "_4" .bool)),
      (6,"_18",.use (.copy "(*(*_3).common).lld" .bool)), (7,"_19",.use (.copy "(*(*_3).common).pic" .bool)),
      (8,"_20",.use (.copy "_2" .bool))] &&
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

-- After the slot merge, the section predicate is an external result of
-- Iterator::any. Only the size field of the returned GOT may be cleared.
def tocInputs (t : Table) := writes t [
  (533,"_824",.use (.copy "_61" .other)),
  (533,"_823",.call "bald_elf_types::{bald_elf_types::Arch}::is_ppc64" [.move "_824" .other]),
  (535,"_825",.use (.copy "_56" .bool)), (536,"_826",.use (.copy "_79" .bool)),
  (537,"_828",.other "&(*_3) with_metadata(read _3.metadata)"),
  (537,"_827",.call "core::slice::{[T]}::is_empty" [.move "_828" .other]),
  (539,"_829",.use (.copy "_529" .bool)), (540,"_831",.other "&_54.2"),
  (540,"_830",.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_831" .other]),
  (542,"_837",.other "&(*_5).secs"), (544,"_833",.other "&two-phase-mut _834"),
  (546,"_54.3",.use (.int .u64 0))]

theorem tocOperands : tocInputs data_fn_gather := by decide +kernel

def tocReservation : IO Unit := do
  require fn_gather [(542,"::deref"),(543,"::iter"),(544,"::any"),(544,"::collect::{closure#26}")]
  -- PPC64, LLD, PIC, no DSOs, short reach, no slots, section at risk.
  sequences "PPC64 GOT size" fn_gather 7
    (fun b => [(534,bit (b 0)),(535,bit (b 1)),(536,bit (b 2)),(538,bit (b 3)),
      (539,bit (b 4)),(541,bit (b 5)),(545,bit (b 6))])
    (fun b => if b 0 && !b 1 && !b 2 && b 3 && b 4 && b 5 && b 6 then ["clear"] else [])
    [(546,"_54.3 = const 0u64","clear")]
    {entry := 533,stop := [551]} [534,535,536,538,539,541,545]
  rejectChanges data_fn_gather tocInputs [
    (533,"_824",.use (.copy "_56" .bool)),(535,"_825",.use (.bool false)),
    (536,"_826",.use (.bool false)),(537,"_828",.other "&(*_2)"),
    (539,"_829",.use (.bool true)),(540,"_831",.other "&_54.3"),
    (542,"_837",.other "&(*_5)"),(546,"_54.3",.use (.int .u64 8))]

def dispatch : IO Unit := do
  require fn_dispatch [(5,", false>("),(9,", true>("),(19,", bald_elf_ppc64::V2>"),
    (21,", bald_elf_ppc64::V1>"),(29,", bald_elf_ppc64::V2Be>")]
  require fn_gather [(43,"::is_arm"),(49,"::is_loongarch"),(54,"::is_aarch64"),(59,"::Arch}::eq")]
  rejectExchange fn_dispatch 0 "X32" "X86" [[Scan.Mir.scanner .X86_64]] scans
    {choices := [[(0,"X32")]]}
  for a in Wire.all do
    let name := ((reprStr a).splitOn ".").getLast?.getD ""
    let target := arm (a == .X86_64) "X86" "X86_64"
    rejectExchange fn_dispatch 0 name target [[Scan.Mir.scanner a]] scans {choices := [[(0,name)]]}
    decisions "flavor reservation" fn_gather 1
      (fun b => [(41,bit (b 0)),(44,bit (Backend.Mir.is_arm a)),(47,bit (b 0)),
        (50,bit (Backend.Mir.is_loongarch a)),(53,bit (b 0)),(55,bit (Backend.Mir.is_aarch64 a)),
        (60,bit (a == .M68k))])
      (fun b => Scan.Mir.reserve a (b 0))
      [(45,"const 3u64",3),(51,"const 1u64",1),(56,"const 0u64",0),(61,"const 1u64",1),
       (62,"::got_reserved",Scan.Mir.reserved a)]
      {entry := 41,stop := [64]}
      (match a with
        | .Arm => [41,44] | .LoongArch32 => [47,50] | .Aarch64 => [53,55] | .M68k => [60] | _ => [])

-- A consumed call records the section and relocation offset independently
-- of whether the same global is also retained as a dynamic import.
def deferredSite (t : Table) := writes t [
  (4,"_12",.binary .and (.move "_13" .u8) (.read "bald_reloc_scan::GF_DYNAMIC" .u8)),
  (4,"_11",.binary .ne (.move "_12" .u8) (.int .u8 0)),
  (5,"_17",.other "&two-phase-mut (*_4).relaxed_imports"),
  (5,"_18",.use (.copy "_5" .other)),
  (5,"_16",.call "alloc::vec::{alloc::vec::Vec<T>}::push" [.move "_17" .other,.move "_18" .other]),
  (8,"_23",.use (.copy "_5" .other)),
  (14,"_27",.other "&two-phase-mut (*_4).consumed_deferred"),
  (15,"_25",.other "&two-phase-mut (*(*_26))"),
  (15,"_29",.use (.copy "_2" .usize)),
  (15,"_30",.use (.copy "(*_3).r_offset" .u64)),
  (15,"_28",.construct "()<usize, u64>" none [.move "_29" .usize,.move "_30" .u64]),
  (15,"_24",.call "alloc::vec::{alloc::vec::Vec<T>}::push" [.move "_25" .other,.move "_28" .other])]

def nonallocInputs (t : Table) := writes t [
  (425,"_690",.use (.copy "_7.prepare.gc_sections" .bool)),
  (438,"_714",.use (.copy "_707" .bool)),
  (439,"_716",.other "&_697"),
  (439,"_715",.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_716" .other]),
  (442,"_725",.other "&_697"),
  (443,"_727",.use (.copy "_56" .bool)),
  (443,"_726",.not (.move "_727" .bool)),
  (443,"_717",.call "bald_layout_dyn_inputs::nonalloc::referenced"
    [.move "_718" .other,.move "_719" .other,.move "_720" .other,.move "_721" .other,
     .move "_722" .other,.move "_726" .bool]),
  (444,"_729",.other "&two-phase-mut _620"),
  (444,"_730",.use (.move "_717" .other)),
  (444,"_728",.call "alloc::vec::{impl core::iter::traits::collect::Extend<T> for alloc::vec::Vec<T>}::extend"
    [.move "_729" .other,.move "_730" .other])]

def sections : IO Unit := do
  require fn_dropped [(0,"::DROPPED")]
  require fn_merged [(0,"::MERGE_SEC")]
  require fn_ehFrame [(0,"::EH_FRAME_SEC")]
  require fn_sections [(3,".common).all_errors"),(4,"::len"),(5," > const 1usize"),(11,"::next"),(14,"::scan_section<")]
  -- Only the second scan, for the list of errors, takes the sections one by one.
  decisions "sections" fn_sections 2 (fun b => [(3,bit (b 0)),(5,bit (b 1))]) (fun b => b 0 && b 1)
    [(6,"::scan_each_section<",true),(9,"::into_iter",false)] {entry := 3,stop := [6,9]} [3,5]
  decisions "each section" fn_sections 1 (fun b => [(12,arm (b 0) "Some" "None")]) (· 0)
    [(14,"::scan_section<",true),(13,"Result::Ok",false)] {entry := 11,stop := [13,14]} [12]
  require fn_section [(0,"::get"),(1,"::unwrap"),(2,"::{promoted_const#2}"),
    (5,"::{promoted_const#1}"),(9,"::{promoted_const}"),(14,"::DEBUG")]
  rejectChanges data_fn_section allocation [
    (14,"_24",.binary .or (.move "_25" .u64) (.move "_28" .u64)),
    (14,"_29",.use (.copy "_26" .usize)),(14,"_32",.use (.copy "_25" .u64)),
    (14,"_32",.use (.copy "_28" .u64))]
  decisions "section" fn_section 6
    (fun b =>
      let output : Nat := if b 4 then 3 else 1
      let input : Nat := if b 5 then 6 else 4
      [(3,bit (b 0)),(6,bit (b 1)),(10,bit (b 2)),(14,bit (b 3)),
       (15,bit ((output &&& input) &&& 2 != 0))])
    (fun b => Scan.Mir.sectionRoute (b 0) (b 1) (b 2) (b 3) (b 4 && b 5))
    [(8,"Result::Ok",0),(108,"Result::Ok",0),(11,"::eh_frame",1),(16,"::relas_for",2)]
    {stop := [8,108,11,16]} [3,6,10,14,15]
  decisions "checked rows" fn_rows 2 (fun b => [(0,bit (b 0)),(1,bit (b 1))]) (fun b => b 0 || b 1)
    [(2,"::scan_checked_relocations<",true),(5,"::len",false)] {stop := [2,5]} [0,1]
  decisions "rows" fn_rows 1 (fun b => [(6,bit (b 0))]) (· 0)
    [(7,"::scan_relocation<",true),(25,"Result::Ok",false)] {entry := 5,stop := [7,25]} [6]
  require fn_checked [(7,"::sym"),(9,"::len"),(10," >= ")]
  decisions "bad symbol" fn_checked 2
    (fun b => [(8,bit (b 0)),(10,bit (b 1))]) (fun b => Scan.Mir.bad (b 0) (b 1))
    [(17,"::push",true),(26,"::scan_relocation<",false)] {entry := 8,stop := [17,26]} [8,10]
  sequences "refused row" fn_checked 2 (fun b => [(27,arm (b 0) "Err" "Ok"),(31,bit (b 1))])
    (fun b => (if b 0 then ["keep"] else []) ++ (if b 0 && !b 1 then ["stop"] else ["next"]))
    [(30,"::refuse","keep"),(28," panic.+ ","next"),(32," panic.+ ","next"),(47,"::finish","stop")]
    {entry := 27,stop := [4,48]} [27,31]
  require fn_row [(2,"::classify"),(7,"::DEBUG"),(9,"::absolute")]
  sequences "remember absolute" fn_row 3
    (fun b => [(7,bit (b 0)),(8,bit (b 1)),(10,bit (b 2))])
    (fun b => if Scan.Mir.remember (b 0) (b 1) (b 2) then [true] else [])
    [(12,"::push",true)] {entry := 7,stop := [15]} [7,8,10]
  require fn_behind [(1,"::len"),(3,"::at"),(4,"::note_reference")]
  decisions "consumed relocations" fn_behind 1 (fun b => [(2,bit (b 0))]) (· 0)
    [(4,"::note_reference",true),(6,"()",false)] {entry := 1,stop := [4,6]} [2]
  require fn_note [(1,"::global"),(4,"GF_DYNAMIC"),(5,".relaxed_imports"),
    (8,".resolution).globals"),(14,".consumed_deferred"),(14,"::get_or_insert_with")]
  sequences "note consumed" fn_note 3
    (fun b => [(2,arm (b 0) "Some" "*"),(4,bit (b 1)),
      (10,arm (b 2) "DeferredUndef" "*"),(13,bit (b 2))])
    (fun b =>
      (if Scan.Mir.note (b 0) (b 1) then ["import"] else []) ++
      (if Scan.Mir.noteDeferred (b 0) (b 2) then ["deferred"] else []))
    [(5,"::push","import"),(15,"::push","deferred")] {stop := [20]} [2,4,13]
  decisions "deferred definition" fn_note 1
    (fun b => [(10,arm (b 0) "DeferredUndef" "*")]) (· 0)
    [(11,"const true",true),(12,"const false",false)] {entry := 10,stop := [13]} [10]
  rejectChanges data_fn_note deferredSite [
    (15,"_29",.use (.int .usize 0)), (15,"_30",.use (.int .u64 0))]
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
  require fn_gather [(437,"::any"),(439,"::is_empty")]
  sequences "non-allocated imports" fn_gather 3
    (fun b => [(425,bit (b 0)),(438,bit (b 1)),(440,bit (b 2))])
    (fun b => if b 0 && b 1 && !b 2 then ["find","extend"] else [])
    [(443,"::nonalloc::referenced","find"),(444,"::extend","extend")]
    {entry := 425,stop := [458]} [425,438,440]
  rejectChanges data_fn_gather nonallocInputs [
    (425,"_690",.use (.bool true)),(443,"_726",.use (.move "_727" .bool))]

def collect : IO Unit := do
  -- Only links with an IFUNC take the loop that asks what one needs, and the target's hook runs after that.
  sequences "IFUNC loop" fn_row 2
    (fun b => [(17,bit (b 0)),(20,residual (b 1))])
    (fun b => (if b 0 then ["ask"] else []) ++ (if b 0 && b 1 then [] else ["scan"]))
    [(18,"::scan_ifunc","ask"),(35,"::scan<","scan")] {entry := 17,stop := [23,36]} [17,20]
  require fn_reference [(3,"::collect_ifunc"),(9,"EM_PPC64"),(10,"const 2u32"),
    (12,"GF_RELAXABLE"),(14,"::absolute"),(17,"::is_some_and"),(25,"::IFUNC"),(39,"::absolute"),
    (40,"::collected_ifunc"),(42,"_59 = &two-phase-mut (*_4).ifunc_targets")]
  require fn_collected [(2,"::ifunc_target"),(6,".lld"),(7,".pic"),(9,"::direct_ifunc_word")]
  rejectChanges data_fn_globalIfunc globalTest [
    (1,"_0",.binary .ne (.move "_4" .u8) (.move "_9" .u8))]
  let direct := ["3u16","40u16","62u16","243u16"]
  for label in direct ++ ["*"] do
    check "direct machine set" fn_reference [[label != "*"]]
      [(6,"const true",true),(7,"const false",false)] []
      {entry := 5,stop := [8],choices := [[(5,label)]]}
  decisions "collect IFUNC" fn_reference 7
    (fun b => [(4,bit (b 0)),(5,arm (b 1) "3u16" "*"),(8,bit (b 1)),
      (9,bit (b 2)),(10,bit (b 3)),(12,bit (b 4)),(15,bit (b 5)),(18,bit (b 6))])
    (fun b => Scan.Mir.collect true (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6))
    [(25,"::IFUNC",true),(60,"Result::Ok",false)]
    {entry := 3,stop := [25,60]} [4,8,9,10,12,15,18]
  sequences "IFUNC target" fn_reference 3
    (fun b => [(25,arm (b 0) "Collect" "CollectAllocated"),(38,bit (b 0 || b 1)),(41,arm (b 2) "Some" "*")])
    (fun b => if (b 0 || b 1) && b 2 then ["push"] else [])
    [(42,"::push","push")]
    {entry := 25,stop := [42,57,58]} [38,41]
  rejectExchange fn_reference 25 "Collect" "Refuse" [[true]]
    [(26,"const true",true),(28,"::gidx",false)] {entry := 25,stop := [26,28],choices := [[(25,"Collect")]]}
  -- A pushed target is one that this function returns.
  decisions "collected IFUNC" fn_collected 6
    (fun b => [(4,arm (b 1) "Continue" "Break"),(5,bit (b 0)),(6,bit (b 2)),(7,bit (b 3)),(8,bit (b 4)),(10,bit (b 5))])
    (fun b => Scan.Mir.push true (b 0) (b 1) (b 2) (b 3) (b 4) (b 5))
    [(13,"Option::Some",true),(11,"Option::None",false),(15,"::from_residual",false)]
    {entry := 0,stop := [11,13,15]} [4,5,6,7,8,10]

/-- What the two functions decide together. -/
theorem pushed (anywhere alloc target lld pic absolute word : Bool) :
    Scan.Mir.push anywhere alloc target lld pic absolute word =
      ((anywhere || alloc) && Scan.Mir.push true alloc target lld pic absolute word) := by
  revert anywhere alloc target lld pic absolute word; decide

open Control_bald_reloc_ifunc_address in
def direct : IO Unit := do
  require fn_direct [(0,"_8 = bald_reloc_scan_loop::direct_ifunc_word::{closure} {"),
    (1,"_15 = bald_reloc_scan_loop::direct_ifunc_word::{closure#1} {")]
  decisions "word with an addend" fn_direct 1 (fun b => [(0,bit (b 0))]) (· 0)
    [(1,"::gnu_direct_word",true),(4,"const false",false)] {} [0]
  rejectChanges data_fn_direct directInputs [
    (0,"_6",.binary .and (.move "_7" .u32) (.int .u32 1)),(0,"_10",.binary .ne (.move "_11" .i64) (.int .i64 0))]
  require fn_importedWord [(0,"::gidx"),(1,"::is_some_and"),(1,"::{closure}")]
  require fn_preemptible [(0,"::contains")]
  require fn_zeroWord [(0,".rela).r_offset"),(1,"::unwrap_or"),(2,"const 4usize"),(3,"::and_then"),
    (3,"_10 = &_1"),(3,"_11 = &_2"),(4,"::{promoted_const}"),(4,"::eq")]
  require fn_asksZero [(0,"::holds_no_addend")]
  require fn_zeros [(0,"[const 0u8; 4usize]")]
  require fn_wordSlice [(0,"::section_bytes"),(4,"::Range"),(4,"::get")]
  require fn_directWord [(2,"const 2u32"),(3,"TraitClause0::call_once(move _6"),(3,"_6 = move _3"),
    (7,"TraitClause1::call_once(move _8"),(7,"_8 = move _4")]
  let sites (preemptible zero v2 : Bool) : List (Site Bool) :=
    [(1,"const true",true),(2,"_0 = move _5 == const 2u32",v2),(3,"::call_once",preemptible),
     (7,"::call_once",zero),(13,"const false",false)]
  rejectExchange fn_directWord 0 "62u16" "21u16" [[true]] (sites false false false) {choices := [[(0,"62u16")]]}
  for m in [3,40,20,21,62,243,183] do
    let key := if m == 183 then "*" else s!"{m}u16"
    for preemptible in [false,true] do
      for zero in [false,true] do
        for v2 in [false,true] do
          check s!"direct IFUNC word {m}" fn_directWord [[Scan.Mir.direct m false v2 preemptible zero]]
            (sites preemptible zero v2) [] {choices := [[(0,key)]]}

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
  require fn_ifunc [(0,"::is_empty"),(3,"::filter"),(33,"::{promoted_const#3}"),
    (36,"::{promoted_const#2}"),(38,"::is_empty"),(50,"::address_entry"),
    (53,"::ifunc_got_resolver"),(57,"::is_some_and")]
  require fn_imported [(0,"::contains")]
  sequences "IFUNC descriptors" fn_ifunc 2
    (fun b => [(1,bit (b 0)),(4,arm (b 1) "Some" "*")])
    (fun b => if Scan.Mir.descriptors (b 0) (b 1) then [true] else [])
    [(5,".igot",true)] {stop := [5,33]} [1,4]
  sequences "extra GOT" fn_ifunc 3
    (fun b => [(34,bit (b 0)),(37,bit (b 1)),(39,bit (b 2))])
    (fun b => if Scan.Mir.extra (b 0) (b 1) (b 2) then [true] else [])
    [(42,"::eq",true)] {entry := 33,stop := [42,112]} [34,37,39]
  decisions "import exclusion" fn_ifunc 2
    (fun b => [(55,arm (b 0) "Global" "*"),(58,bit (b 1))]) (fun b => b 0 && b 1)
    [(59,"const true",true),(61,"const false",false)] {entry := 55,stop := [62]} [55,58]
  sequences "IFUNC resolver" fn_ifunc 6
    (fun b => [(51,arm (b 0) "Some" "*"),(52,arm (b 1) "0i64" "*"),(54,bit (b 2)),
      (55,arm (b 3) "Global" "*"),(58,bit (b 4 && b 5)),(62,bit (b 3 && b 4 && b 5))])
    (fun b => if Scan.Mir.gotResolver (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) then [true] else [])
    [(63,"::get",true)] {entry := 50,stop := [63,105,106,107]} [51,52,54,62]

end ScanPaths

def main : IO Unit := do
  ScanPaths.dispatch
  ScanPaths.tocReservation
  ScanPaths.sections
  ScanPaths.collect
  ScanPaths.direct
  ScanPaths.synthetic
  IO.println "Checked 21 scanner targets, GOT codes and reservations, section, import, deferred TLS and IFUNC decisions."
