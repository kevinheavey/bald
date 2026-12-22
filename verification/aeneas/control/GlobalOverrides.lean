import GlobalSources
import GlobalGraph

/-! The linker, PLT and copy routes all pass a u64 to
SymbolValue::resolved. Track which value it is, including the
two architecture-dependent choices hidden by the event graph. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_layout_assign_values
namespace GlobalEffects.Inputs

def thumb (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)), (0,"_4",.other "&(*(*_3))"),
  (0,"_6",.other "&(*_1._0)"), (0,"_5",.other "&(*_6)"),
  (0,"_0",.call "std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::contains"
    [.move "_4" .other,.move "_5" .other])]

def stub (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)), (0,"_4",.use (.copy "(*_3)" .other)),
  (0,"_5",.other "&(*_1._1)"), (0,"_6",.use (.copy "_4" .other)),
  (0,"_7",.use (.copy "(*_1._0).synthetic.iplt_addr" .u64)),
  (0,"_8",.use (.copy "(*_1._0).synthetic.igot_addr" .u64)),
  (0,"_0",.call (preparation ++ "ifunc_address") [.move "_5" .other,.move "_6" .other,.move "_7" .u64,.move "_8" .u64])]

def isCopy (t : Table) := writes t [
  (0,"_3",.use (.move "_2.0" .other)), (0,"_4",.other "&(*(*_3)).global"), (0,"_5",.other "&(*(*_1)._0)"),
  (0,"_0",.call "bald_input_types::{impl core::cmp::PartialEq<bald_input_types::GlobalId> for bald_input_types::GlobalId}::eq"
    [.move "_4" .other,.move "_5" .other])]

def aliases (t : Table) := writes t [
  (259,"_610",.use (.copy "_2" .usize)), (259,"_609",.call globalId [.move "_610" .usize]),
  (266,"_625",.other "&(*_1)"), (266,"_628",.other "&(*_4)"),
  (266,"_627",.call "bald_resolve_types::{bald_resolve_types::Global<'link>}::name" [.move "_628" .other]),
  (267,"_626",.other "&(*_627) with_metadata(read _627.metadata)"),
  (267,"_624",.call (resolver ++ "linker_value") [.move "_625" .other,.move "_626" .other]),
  (268,"_623",.call branch [.move "_624" .other]),
  (270,"_631",continued "_623"), (270,"_622",.use (.copy "_631" .u64)),
  (271,"_633",.use (.copy "_622" .u64)), (271,"_637",.other "&(*_1).script_thumb"),
  (271,"_636",.call (option ++ "as_ref") [.move "_637" .other]), (272,"_639",.other "&_609"),
  (272,"_635",.call (option ++ "is_some_and") [.move "_636" .other,.move "_638" .other]),
  (273,"_634",.call "core::convert::num::{impl core::convert::From<bool> for u64}::from" [.move "_635" .bool]),
  (274,"_632",.binary .or (.move "_633" .u64) (.move "_634" .u64)),
  (274,"_641",.other "&(*_9).slots"), (274,"_645",.use (.copy "_609" .other)),
  (274,"_644",.call got [.move "_645" .other]), (275,"_643",.other "&_644"), (275,"_642",.other "&(*_643)"),
  (275,"_640",.call slots [.move "_641" .other,.move "_642" .other]),
  (276,"_647",.use (.copy "_640" .other)), (276,"_648",.use (.copy "_632" .u64)),
  (276,"_650",.other "&(*(*_1).layout)"), (276,"_651",.other "&(*(*_1).prep)"),
  (276,"_646",.call (option ++ "map_or") [.move "_647" .other,.move "_648" .u64,.move "_649" .other])] &&
  captures t 272 "_638" (general ++ "{closure#11}<") [.move "_639" .other] &&
  captures t 276 "_649" (general ++ "{closure#12}<") [.move "_650" .other,.move "_651" .other]

def width (t : Table) := writes t [
  (365,"_790",.use (.copy "_646" .u64)), (365,"_793",.use (.copy "(*(*_1).prep).1" .other)),
  (365,"_792",.call "bald_elf_types::{bald_elf_types::Arch}::is_32bit" [.move "_793" .other]),
  (367,"_795",.use (.copy "_646" .u64)), (367,"_794",.cast .u32 (.move "_795" .u64)),
  (367,"_791",.call "core::convert::num::{impl core::convert::From<u32> for u64}::from" [.move "_794" .u32]),
  (369,"_791",.use (.copy "_646" .u64)), (370,"_799",.other "&(*(*_1).prep).1"), (370,"_800",.other "&(*_832)"),
  (370,"_798",.call "bald_elf_types::{impl core::cmp::PartialEq<bald_elf_types::Arch> for bald_elf_types::Arch}::eq"
    [.move "_799" .other,.move "_800" .other]),
  (372,"_797",.use (.copy "_790" .u64)), (373,"_797",.use (.copy "_791" .u64)),
  (374,"_796",resolved "_797"), assignment 375 "_796"] &&
  promoted t 370 "_832" "{promoted_const}"

def plt (t : Table) := writes t [
  (529,"_420",.other "&(*(*_1).layout).dyn_info"), (530,"_421",.other "&((*_420) as variant core::option::Option::Some)._0"),
  (530,"_423",.use (.copy "_2" .usize)), (530,"_422",.call globalId [.move "_423" .usize]),
  (546,"_443",.other "&(*_421)"), (546,"_446",.other "&(*_6)"), (546,"_445",.call vec [.move "_446" .other]),
  (547,"_444",.other "&(*_445) with_metadata(read _445.metadata)"), (547,"_447",.use (.copy "_422" .other)),
  (547,"_442",.call "bald_layout_types::{bald_layout_types::DynInfo}::plt_addr"
    [.move "_443" .other,.move "_444" .other,.move "_447" .other]),
  (549,"_448",.use (.copy "(_442 as variant core::option::Option::Some)._0" .u64)),
  (567,"_469",.use (.copy "_412" .bool)), (569,"_470",.use (.bool true)), (570,"_470",.use (.bool false)),
  (572,"_471",.use (.copy "_448" .u64)), (572,"_475",.other "&(*_421).metadata.plt_syms"),
  (572,"_474",.call "alloc::vec::{alloc::vec::Vec<T>}::len" [.move "_475" .other]),
  (573,"_473",.cast .u64 (.move "_474" .usize)),
  (573,"_472",.call "bald_elf_ppc64::plt_notoc_shift" [.move "_473" .u64]),
  (574,"_476",.binary (.add .panic) (.copy "_471" .u64) (.copy "_472" .u64)), (574,"_468",.use (.move "_476" .u64)),
  (575,"_468",.use (.copy "_448" .u64)), (576,"_478",.use (.copy "_468" .u64)),
  (576,"_477",resolved "_478"), assignment 577 "_477"]

def copy (t : Table) := writes t [
  (581,"_484",.other "&(*_421).metadata.copies"), (581,"_483",.call vec [.move "_484" .other]),
  (582,"_482",.other "&(*_483) with_metadata(read _483.metadata)"),
  (582,"_481",.call "core::slice::{[T]}::iter" [.move "_482" .other]),
  (583,"_480",.other "&two-phase-mut _481"), (583,"_486",.other "&_422"),
  (583,"_479",.call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::find"
    [.move "_480" .other,.move "_485" .other]),
  (585,"_487",.use (.copy "(_479 as variant core::option::Option::Some)._0" .other)),
  (585,"_489",.use (.copy "(*_487).address" .u64)), (585,"_488",resolved "_489"), assignment 586 "_488"] &&
  captures t 583 "_485" (general ++ "{closure#8}<") [.move "_486" .other]

def edges (ps : Chunks) := ([
  (365,Exit.jump 366), (366,flag "_792" 367 369), (367,.jump 368), (368,.jump 370), (369,.jump 370),
  (370,.jump 371), (371,flag "_798" 372 373), (372,.jump 374), (373,.jump 374), (374,.jump 375),
  (567,flag "_469" 568 575), (568,.switch (.variant "(*_421).metadata.arch")
    [("bald_elf_types::Arch::Ppc64",569),("bald_elf_types::Arch::Ppc64Be",569)] (some 570)),
  (569,.jump 571), (570,.jump 571), (571,flag "_470" 572 575), (572,.jump 573), (573,.jump 574),
  (574,.jump 576), (575,.jump 576), (576,.jump 577)] : List (Nat × Exit)).all fun (i,e) =>
    (read ps i).join.map Block.exit == some e

def overrides (t : Table) := aliases t && width t && plt t && copy t

def helpers := thumb data_fn_thumb && stub data_fn_stub && isCopy data_fn_isCopy &&
  writes data_fn_x32 [(0,"_1",.construct "bald_elf_types::Arch" (some 22) []), (0,"_0",.other "&_1")] &&
  straight fn_x32 0 && straight fn_thumb 1 && straight fn_stub 1 && straight fn_isCopy 1

set_option maxHeartbeats 20000000
set_option maxRecDepth 32768

theorem computed : overrides data_fn_general && helpers && edges blocks := by decide +kernel

#print axioms computed

end GlobalEffects.Inputs
