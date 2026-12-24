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

-- Each section's work runs in a closure, which gets its target and its index.
def placement (t : Table) := writes t [
  (13,"_24",.use (.copy "_3" .other)),(13,"_25",.use (.copy "_21" .usize)),
  (13,"_23",.call "bald_layout_placement::{bald_layout_placement::ScanTargets<'a>}::get"
    [.move "_24" .other,.move "_25" .usize]),
  (14,"_22",.call "core::option::{core::option::Option<T>}::unwrap" [.move "_23" .other]),
  (22,"_35",.other "&_22"),(22,"_37",.other "&(*_2)"),(22,"_38",.other "&_21"),(22,"_40",.other "&_14"),
  -- A refused section is recorded, and the loop goes on.
  (24,"_42",.use (.move "(_32 as variant core::result::Result::Err)._0" .other)),
  (24,"_44",.other "&_14"),(24,"_45",.use (.move "_42" .other)),
  (24,"_43",.call "bald_undefined_references::refused::{bald_undefined_references::refused::Collector}::push"
    [.move "_44" .other,.move "_45" .other])]

-- Unloaded input words remain unallocated even in a loaded output.
def allocation (t : Table) := writes t [
  (4,"_13",.use (.copy "(*(*_1)._0)" .other)),
  (4,"_12",.call "bald_layout_placement::{bald_layout_placement::PlacementTarget}::output_index"
    [.move "_13" .other]),
  (5,"_11",.use (.copy "(*(*(*(*_1)._2).common).section_flags)[copy _12]" .u64)),
  (5,"_15",.use (.copy "(*(*_1)._3)" .usize)),
  (5,"_14",.use (.copy "(*(*(*(*_1)._2).obj).sections)[copy _15].sh_flags" .u64)),
  (5,"_10",.binary .and (.move "_11" .u64) (.move "_14" .u64)),
  (5,"_18",.use (.copy "_10" .u64)),
  (5,"_17",.binary .and (.move "_18" .u64) (.read "bald_elf_types::SHF_ALLOC" .u64)),
  (5,"_16",.binary .ne (.move "_17" .u64) (.int .u64 0)),
  (6,"_20",.use (.copy "_16" .bool)),(18,"_60",.use (.copy "_16" .bool)),(35,"_77",.use (.copy "_16" .bool)),
  (18,"_58",.use (.copy "(*(*_1)._3)" .usize)),(35,"_75",.use (.copy "(*(*_1)._3)" .usize)),
  (18,"_53",.other "&(*_42)"),(35,"_73",.other "&(*_42)")]

-- One refused relocation is recorded with its section and offset, and counts as one row.
def refused (t : Table) := writes t [
  (4,"_13",.use (.move "_5" .other)),(5,"_21",.other "&(*(*_1).refused)"),(5,"_22",.use (.move "_12" .other)),
  (5,"_23",.other "&(*(*(*_3).cx).obj)"),(5,"_25",.use (.copy "(*_3).shndx" .usize)),
  (5,"_26",.use (.copy "(*(*_3).rela).r_offset" .u64)),
  (5,"_24",.construct "()<usize, u64>" none [.move "_25" .usize,.move "_26" .u64]),
  (5,"_20",.call "bald_undefined_references::refused::{bald_undefined_references::refused::Collector}::accept"
    [.move "_21" .other,.move "_22" .other,.move "_23" .other,.move "_24" .other]),
  (6,"_0",.construct "core::result::Result<usize, anyhow::Error>" (some 0) [.move "_20" .usize])]

-- GNU ld's choice reads the file's machine and ABI, and is kept for words without an addend.
def directInputs (t : Table) := writes t [
  (0,"_5",.use (.copy "(*(*_1.cx).obj).e_machine" .u16)),(0,"_7",.use (.copy "(*(*_1.cx).obj).e_flags" .u32)),
  (0,"_6",.binary .and (.move "_7" .u32) (.int .u32 3)),
  (0,"_4",.construct "()<u16, u32>" none [.move "_5" .u16,.move "_6" .u32]),
  (0,"_2",.use (.copy "_4.0" .u16)),(0,"_3",.use (.copy "_4.1" .u32)),
  (0,"_13",.use (.copy "(*_1.rela).r_addend" .i64)),(0,"_12",.binary .eq (.move "_13" .i64) (.int .i64 0)),
  (1,"_14",.use (.copy "_2" .u16)),(1,"_15",.use (.copy "_3" .u32)),
  (1,"_16",.use (.copy "_8" .other)),(1,"_17",.use (.copy "_10" .other)),
  (1,"_0",.call "bald_reloc_ifunc_address::gnu_direct_word"
    [.move "_14" .u16,.move "_15" .u32,.move "_16" .other,.move "_17" .other])]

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
    placement data_fn_sections && allocation data_fn_section && refused data_fn_hook &&
    directInputs data_fn_direct &&
    writes data_fn_row [
      (0,"_9",.use (.copy "_4.0" .bool)), (0,"_10",.use (.copy "_4.1" .bool)),
      (2,"_17",.use (.copy "_10" .bool)), (25,"_56",.use (.copy "_9" .bool)), (33,"_80",.use (.copy "_9" .bool))] &&
    writes data_fn_word [(1,"_5",.use (.copy "_3" .bool))] &&
    writes data_fn_reference [
      (0,"_8",.use (.copy "(*_3).alloc" .bool)), (26,"_39",.use (.copy "_8" .bool)),
      (31,"_48",.use (.copy "_8" .bool))] &&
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
  (366,"_721",.use (.copy "_7.prepare.gc_sections" .bool)),
  (379,"_745",.use (.copy "_738" .bool)),
  (380,"_747",.other "&_728"),
  (380,"_746",.call "alloc::vec::{alloc::vec::Vec<T>}::is_empty" [.move "_747" .other]),
  (383,"_756",.other "&_728"),
  (384,"_758",.use (.copy "_56" .bool)),
  (384,"_757",.not (.move "_758" .bool)),
  (384,"_748",.call "bald_layout_dyn_inputs::nonalloc::referenced"
    [.move "_749" .other,.move "_750" .other,.move "_751" .other,.move "_752" .other,
     .move "_753" .other,.move "_757" .bool]),
  (385,"_760",.other "&two-phase-mut _651"),
  (385,"_761",.use (.move "_748" .other)),
  (385,"_759",.call "alloc::vec::{impl core::iter::traits::collect::Extend<T> for alloc::vec::Vec<T>}::extend"
    [.move "_760" .other,.move "_761" .other])]

def sections : IO Unit := do
  require fn_dropped [(0,"::DROPPED")]
  require fn_merged [(0,"::MERGE_SEC")]
  require fn_ehFrame [(0,"::EH_FRAME_SEC")]
  require fn_sections [(13,"::get"),(14,"::unwrap"),(15,"::{promoted_const#1}"),(18,"::{promoted_const}"),
    (22,"_0: move _35, _1: move _36, _2: move _37, _3: move _38, _4: move _39, _5: move _40"),
    (22,"::call_mut")]
  require fn_section [(0,"::{promoted_const}"),(5,"::DEBUG"),(18,"true>"),(35,"false>")]
  rejectChanges data_fn_section allocation [
    (5,"_10",.binary .or (.move "_11" .u64) (.move "_14" .u64)),
    (5,"_15",.use (.copy "_12" .usize)),(5,"_18",.use (.copy "_11" .u64)),
    (5,"_18",.use (.copy "_14" .u64)),(35,"_77",.use (.bool true))]
  rejectChanges data_fn_sections placement [(22,"_35",.other "&_23"),(24,"_44",.other "&_45")]
  -- The loop skips discarded and merged sections, and gives every other one to the closure.
  decisions "skipped section" fn_sections 2 (fun b => [(16,bit (b 0)),(19,bit (b 1)),(23,"*")])
    (fun b => Scan.Mir.sectionRoute (b 0) (b 1) true false false)
    [(6,"::next",0),(22,"::call_mut",1)] {entry := 13,stop := [6,22]} [16,19]
  -- After a refusal the next section still follows.
  decisions "refused section" fn_sections 1 (fun b => [(23,arm (b 0) "Err" "*")]) (· 0)
    [(24,"::push",true),(6,"::next",false)] {entry := 23,stop := [24,6]} [23]
  check "after a refused section" fn_sections [[true]] [(6,"::next",true)] [] {entry := 24,stop := [6]}
  decisions "section" fn_section 4
    (fun b =>
      let output : Nat := if b 2 then 3 else 1
      let input : Nat := if b 3 then 6 else 4
      [(1,bit (b 0)),(5,bit (b 1)),(6,bit ((output &&& input) &&& 2 != 0))])
    (fun b => Scan.Mir.sectionRoute false false (b 0) (b 1) (b 2 && b 3))
    [(102,"Result::Ok",0),(2,"::eh_frame",1),(7,"::relas_for",2)]
    {stop := [102,2,7]} [1,5,6]
  decisions "IFUNC rows" fn_section 1 (fun b => [(17,bit (b 0))]) (· 0)
    [(18,"::scan_rows_with_ifuncs",true),(35,"::scan_rows<",false)] {entry := 17,stop := [18,35]} [17]
  require fn_row [(3,"::sym"),(4,"::len"),(5," >= ")]
  decisions "bad symbol" fn_row 2
    (fun b => [(2,bit (b 0)),(5,bit (b 1))]) (fun b => Scan.Mir.bad (b 0) (b 1))
    [(6,"::sym",true),(20,"::classify",false)] {entry := 2,stop := [6,20]} [2,5]
  -- The loop asks `Scanner`, which leaves out debug sections before it asks the target.
  require fn_word [(0,"::DEBUG")]
  decisions "ask about absolute" fn_word 2
    (fun b => [(0,bit (b 0)),(1,bit (b 1))]) (fun b => Scan.Mir.remember (b 0) (b 1) true)
    [(2,"const false",false),(3,"::absolute",true)] {} [0,1]
  sequences "remember absolute" fn_row 1
    (fun b => [(26,bit (b 0))]) (fun b => if b 0 then [true] else [])
    [(28,"::push",true)] {entry := 25,stop := [31]} [26]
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
  require fn_gather [(378,"::any"),(380,"::is_empty")]
  sequences "non-allocated imports" fn_gather 3
    (fun b => [(366,bit (b 0)),(379,bit (b 1)),(381,bit (b 2))])
    (fun b => if b 0 && b 1 && !b 2 then ["find","extend"] else [])
    [(384,"::nonalloc::referenced","find"),(385,"::extend","extend")]
    {entry := 366,stop := [399]} [366,379,381]
  rejectChanges data_fn_gather nonallocInputs [
    (366,"_721",.use (.bool true)),(384,"_757",.use (.move "_758" .bool))]

def collect : IO Unit := do
  -- Only the loop for links with an IFUNC asks what one needs, and the target's hook runs after that.
  sequences "IFUNC loop" fn_hook 1 (fun b => [(0,bit (b 0))])
    (fun b => (if b 0 then ["ask"] else []) ++ ["scan","accept"])
    [(1,"::scan_ifunc","ask"),(4,"::and_then","scan"),(5,"::accept","accept")] {} [0]
  require fn_hook [(3,"Result::Ok"),(4,"::scan::{closure}")]
  rejectChanges data_fn_hook refused [
    (5,"_25",.use (.int .usize 0)),(5,"_26",.use (.int .u64 0)),(5,"_22",.use (.move "_5" .other))]
  require fn_reference [(0,"::collect_ifunc"),(6,"EM_PPC64"),(7,"const 2u32"),
    (9,"GF_RELAXABLE"),(11,"::absolute"),(14,"::is_some_and"),(22,"::IFUNC"),(23,"::eq"),
    (29,"::ifunc_target"),(32,".lld"),(33,".pic"),(34,"::absolute"),(36,"::direct_ifunc_word")]
  rejectChanges data_fn_globalIfunc globalTest [
    (1,"_0",.binary .ne (.move "_4" .u8) (.move "_9" .u8))]
  let direct := ["3u16","40u16","62u16","243u16"]
  for label in direct ++ ["*"] do
    check "direct machine set" fn_reference [[label != "*"]]
      [(3,"const true",true),(4,"const false",false)] []
      {entry := 2,stop := [5],choices := [[(2,label)]]}
  decisions "collect IFUNC" fn_reference 7
    (fun b => [(1,bit (b 0)),(2,arm (b 1) "3u16" "*"),(5,bit (b 1)),
      (6,bit (b 2)),(7,bit (b 3)),(9,bit (b 4)),(12,bit (b 5)),(15,bit (b 6))])
    (fun b => Scan.Mir.collect true (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6))
    [(22,"::IFUNC",true),(66,"Result::Ok",false)]
    {entry := 0,stop := [22,66]} [1,5,6,7,9,12,15]
  sequences "IFUNC target" fn_reference 7
    (fun b => [(22,arm (b 0) "Collect" "CollectAllocated"),(24,bit (b 0)),(26,bit (b 1)),
      (30,arm (b 2) "Some" "*"),(31,bit (b 1)),(32,bit (b 3)),(33,bit (b 4)),
      (35,bit (b 5)),(37,bit (b 6))])
    (fun b => if Scan.Mir.push (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) then ["push"] else [])
    [(41,"::push","push")]
    {entry := 22,stop := [41,52,53]} [24,26,30,31,32,33,35,37]
  rejectExchange fn_reference 22 "Collect" "Refuse" [[true]]
    [(23,"::eq",true),(54,"::gidx",false)] {entry := 22,stop := [23,54],choices := [[(22,"Collect")]]}

open Control_bald_reloc_ifunc_address in
def direct : IO Unit := do
  require fn_direct [(0,"_8 = bald_reloc_scan_loop::direct_ifunc_word::{closure} {"),
    (0,"_10 = bald_reloc_scan_loop::direct_ifunc_word::{closure#1} {")]
  decisions "word with an addend" fn_direct 1 (fun b => [(0,bit (b 0))]) (· 0)
    [(1,"::gnu_direct_word",true),(4,"const false",false)] {} [0]
  rejectChanges data_fn_direct directInputs [
    (0,"_6",.binary .and (.move "_7" .u32) (.int .u32 1)),(0,"_12",.binary .ne (.move "_13" .i64) (.int .i64 0))]
  require fn_importedWord [(0,"::gidx"),(1,"::is_some_and"),(1,"::{closure}")]
  require fn_preemptible [(0,"::contains")]
  require fn_zeroWord [(0,".rela).r_offset"),(1,"::unwrap_or"),(2,"const 4usize"),(3,"::and_then"),
    (3,"_11 = &(*(*_1)._0)"),(3,"_12 = &_3"),(4,"::{promoted_const}"),(4,"::eq")]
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
