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
  (370,"_796",.use (.copy "_646" .u64)), (370,"_799",.use (.copy "(*(*_1).prep).1" .other)),
  (370,"_798",.call "bald_elf_types::{bald_elf_types::Arch}::is_32bit" [.move "_799" .other]),
  (372,"_801",.use (.copy "_646" .u64)), (372,"_800",.cast .u32 (.move "_801" .u64)),
  (372,"_797",.call "core::convert::num::{impl core::convert::From<u32> for u64}::from" [.move "_800" .u32]),
  (374,"_797",.use (.copy "_646" .u64)), (375,"_805",.other "&(*(*_1).prep).1"), (375,"_806",.other "&(*_838)"),
  (375,"_804",.call "bald_elf_types::{impl core::cmp::PartialEq<bald_elf_types::Arch> for bald_elf_types::Arch}::eq"
    [.move "_805" .other,.move "_806" .other]),
  (377,"_803",.use (.copy "_796" .u64)), (378,"_803",.use (.copy "_797" .u64)),
  (379,"_802",resolved "_803"), assignment 380 "_802"] &&
  promoted t 375 "_838" "{promoted_const}"

def plt (t : Table) := writes t [
  (534,"_420",.other "&(*(*_1).layout).dyn_info"), (535,"_421",.other "&((*_420) as variant core::option::Option::Some)._0"),
  (535,"_423",.use (.copy "_2" .usize)), (535,"_422",.call globalId [.move "_423" .usize]),
  (551,"_443",.other "&(*_421)"), (551,"_446",.other "&(*_6)"), (551,"_445",.call vec [.move "_446" .other]),
  (552,"_444",.other "&(*_445) with_metadata(read _445.metadata)"), (552,"_447",.use (.copy "_422" .other)),
  (552,"_442",.call "bald_layout_types::{bald_layout_types::DynInfo}::plt_addr"
    [.move "_443" .other,.move "_444" .other,.move "_447" .other]),
  (554,"_448",.use (.copy "(_442 as variant core::option::Option::Some)._0" .u64)),
  (572,"_469",.use (.copy "_412" .bool)), (574,"_470",.use (.bool true)), (575,"_470",.use (.bool false)),
  (577,"_471",.use (.copy "_448" .u64)), (577,"_475",.other "&(*_421).metadata.plt_syms"),
  (577,"_474",.call "alloc::vec::{alloc::vec::Vec<T>}::len" [.move "_475" .other]),
  (578,"_473",.cast .u64 (.move "_474" .usize)),
  (578,"_472",.call "bald_elf_ppc64::plt_notoc_shift" [.move "_473" .u64]),
  (579,"_476",.binary (.add .panic) (.copy "_471" .u64) (.copy "_472" .u64)), (579,"_468",.use (.move "_476" .u64)),
  (580,"_468",.use (.copy "_448" .u64)), (581,"_478",.use (.copy "_468" .u64)),
  (581,"_477",resolved "_478"), assignment 582 "_477"]

def copy (t : Table) := writes t [
  (586,"_484",.other "&(*_421).metadata.copies"), (586,"_483",.call vec [.move "_484" .other]),
  (587,"_482",.other "&(*_483) with_metadata(read _483.metadata)"),
  (587,"_481",.call "core::slice::{[T]}::iter" [.move "_482" .other]),
  (588,"_480",.other "&two-phase-mut _481"), (588,"_486",.other "&_422"),
  (588,"_479",.call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::find"
    [.move "_480" .other,.move "_485" .other]),
  (590,"_487",.use (.copy "(_479 as variant core::option::Option::Some)._0" .other)),
  (590,"_489",.use (.copy "(*_487).address" .u64)), (590,"_488",resolved "_489"), assignment 591 "_488"] &&
  captures t 588 "_485" (general ++ "{closure#8}<") [.move "_486" .other]

def edges (ps : Chunks) := ([
  (370,Exit.jump 371), (371,flag "_798" 372 374), (372,.jump 373), (373,.jump 375), (374,.jump 375),
  (375,.jump 376), (376,flag "_804" 377 378), (377,.jump 379), (378,.jump 379), (379,.jump 380),
  (572,flag "_469" 573 580), (573,.switch (.variant "(*_421).metadata.arch")
    [("bald_elf_types::Arch::Ppc64",574),("bald_elf_types::Arch::Ppc64Be",574)] (some 575)),
  (574,.jump 576), (575,.jump 576), (576,flag "_470" 577 580), (577,.jump 578), (578,.jump 579),
  (579,.jump 581), (580,.jump 581), (581,.jump 582)] : List (Nat × Exit)).all fun (i,e) =>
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
