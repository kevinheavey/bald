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
  (259,"_617",.use (.copy "_2" .usize)), (259,"_616",.call globalId [.move "_617" .usize]),
  (266,"_632",.other "&(*_1)"), (266,"_635",.other "&(*_4)"),
  (266,"_634",.call "bald_resolve_types::{bald_resolve_types::Global<'link>}::name" [.move "_635" .other]),
  (267,"_633",.other "&(*_634) with_metadata(read _634.metadata)"),
  (267,"_631",.call (resolver ++ "linker_value") [.move "_632" .other,.move "_633" .other]),
  (268,"_630",.call branch [.move "_631" .other]),
  (270,"_638",continued "_630"), (270,"_629",.use (.copy "_638" .u64)),
  (271,"_640",.use (.copy "_629" .u64)), (271,"_644",.other "&(*_1).script_thumb"),
  (271,"_643",.call (option ++ "as_ref") [.move "_644" .other]), (272,"_646",.other "&_616"),
  (272,"_642",.call (option ++ "is_some_and") [.move "_643" .other,.move "_645" .other]),
  (273,"_641",.call "core::convert::num::{impl core::convert::From<bool> for u64}::from" [.move "_642" .bool]),
  (274,"_639",.binary .or (.move "_640" .u64) (.move "_641" .u64)),
  (274,"_648",.other "&(*_9).slots"), (274,"_652",.use (.copy "_616" .other)),
  (274,"_651",.call got [.move "_652" .other]), (275,"_650",.other "&_651"), (275,"_649",.other "&(*_650)"),
  (275,"_647",.call slots [.move "_648" .other,.move "_649" .other]),
  (276,"_654",.use (.copy "_647" .other)), (276,"_655",.use (.copy "_639" .u64)),
  (276,"_657",.other "&(*(*_1).layout)"), (276,"_658",.other "&(*(*_1).prep)"),
  (276,"_653",.call (option ++ "map_or") [.move "_654" .other,.move "_655" .u64,.move "_656" .other])] &&
  captures t 272 "_645" (general ++ "{closure#12}<") [.move "_646" .other] &&
  captures t 276 "_656" (general ++ "{closure#13}<") [.move "_657" .other,.move "_658" .other]

def width (t : Table) := writes t [
  (370,"_803",.use (.copy "_653" .u64)), (370,"_806",.use (.copy "(*(*_1).prep).1" .other)),
  (370,"_805",.call "bald_elf_types::{bald_elf_types::Arch}::is_32bit" [.move "_806" .other]),
  (372,"_808",.use (.copy "_653" .u64)), (372,"_807",.cast .u32 (.move "_808" .u64)),
  (372,"_804",.call "core::convert::num::{impl core::convert::From<u32> for u64}::from" [.move "_807" .u32]),
  (374,"_804",.use (.copy "_653" .u64)), (375,"_812",.other "&(*(*_1).prep).1"), (375,"_813",.other "&(*_845)"),
  (375,"_811",.call "bald_elf_types::{impl core::cmp::PartialEq<bald_elf_types::Arch> for bald_elf_types::Arch}::eq"
    [.move "_812" .other,.move "_813" .other]),
  (377,"_810",.use (.copy "_803" .u64)), (378,"_810",.use (.copy "_804" .u64)),
  (379,"_809",resolved "_810"), assignment 380 "_809"] &&
  promoted t 375 "_845" "{promoted_const}"

def plt (t : Table) := writes t [
  (533,"_424",.other "&(*(*_1).layout).dyn_info"), (534,"_425",.other "&((*_424) as variant core::option::Option::Some)._0"),
  (534,"_427",.use (.copy "_2" .usize)), (534,"_426",.call globalId [.move "_427" .usize]),
  (554,"_450",.other "&(*_425)"), (554,"_453",.other "&(*_6)"), (554,"_452",.call vec [.move "_453" .other]),
  (555,"_451",.other "&(*_452) with_metadata(read _452.metadata)"), (555,"_454",.use (.copy "_426" .other)),
  (555,"_449",.call "bald_layout_types::{bald_layout_types::DynInfo}::plt_addr"
    [.move "_450" .other,.move "_451" .other,.move "_454" .other]),
  (557,"_455",.use (.copy "(_449 as variant core::option::Option::Some)._0" .u64)),
  (575,"_476",.use (.copy "_416" .bool)), (577,"_477",.use (.bool true)), (578,"_477",.use (.bool false)),
  (580,"_478",.use (.copy "_455" .u64)), (580,"_482",.other "&(*_425).metadata.plt_syms"),
  (580,"_481",.call "alloc::vec::{alloc::vec::Vec<T>}::len" [.move "_482" .other]),
  (581,"_480",.cast .u64 (.move "_481" .usize)),
  (581,"_479",.call "bald_elf_ppc64::plt_notoc_shift" [.move "_480" .u64]),
  (582,"_483",.binary (.add .panic) (.copy "_478" .u64) (.copy "_479" .u64)), (582,"_475",.use (.move "_483" .u64)),
  (583,"_475",.use (.copy "_455" .u64)), (584,"_485",.use (.copy "_475" .u64)),
  (584,"_484",resolved "_485"), assignment 585 "_484"]

def copy (t : Table) := writes t [
  (589,"_491",.other "&(*_425).metadata.copies"), (589,"_490",.call vec [.move "_491" .other]),
  (590,"_489",.other "&(*_490) with_metadata(read _490.metadata)"),
  (590,"_488",.call "core::slice::{[T]}::iter" [.move "_489" .other]),
  (591,"_487",.other "&two-phase-mut _488"), (591,"_493",.other "&_426"),
  (591,"_486",.call "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::find"
    [.move "_487" .other,.move "_492" .other]),
  (593,"_494",.use (.copy "(_486 as variant core::option::Option::Some)._0" .other)),
  (593,"_496",.use (.copy "(*_494).address" .u64)), (593,"_495",resolved "_496"), assignment 594 "_495"] &&
  captures t 591 "_492" (general ++ "{closure#9}<") [.move "_493" .other]

def edges (ps : Chunks) := ([
  (370,Exit.jump 371), (371,flag "_805" 372 374), (372,.jump 373), (373,.jump 375), (374,.jump 375),
  (375,.jump 376), (376,flag "_811" 377 378), (377,.jump 379), (378,.jump 379), (379,.jump 380),
  (575,flag "_476" 576 583), (576,.switch (.variant "(*_425).metadata.arch")
    [("bald_elf_types::Arch::Ppc64",577),("bald_elf_types::Arch::Ppc64Be",577)] (some 578)),
  (577,.jump 579), (578,.jump 579), (579,flag "_477" 580 583), (580,.jump 581), (581,.jump 582),
  (582,.jump 584), (583,.jump 584), (584,.jump 585)] : List (Nat × Exit)).all fun (i,e) =>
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
