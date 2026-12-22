import GlobalSources
import GlobalGraph

/-! Guards of resolve_fast and the operands on its fallback path.
The direct calculation is translated separately by Aeneas. -/
open Aeneas.Control Aeneas.Control.Data Observe Control_bald_layout_assign_values
namespace GlobalEffects.Inputs

def guards (t : Table) := arguments t && writes t [
  (1,"_6",.use (.copy sectionRef .other)), (1,"_9",.use (.copy "_6.file" .other)), (1,"_8",indexOf "File" "_9"),
  (2,"_7",.other "&(*(*_1).files)[copy _8]"), (2,"_12",.use (.copy "_6.sym" .other)), (2,"_11",indexOf "Symbol" "_12"),
  (3,"_10",.other "&(*(*(*_7)).symbols)[copy _11]"), (3,"_13",.use (.copy "(*_10).st_shndx" .u16)),
  (3,"_15",.use (.copy "_13" .u16)), (3,"_14",.binary .ne (.move "_15" .u16) (.read "bald_elf_types::SHN_UNDEF" .u16)),
  (4,"_17",.use (.copy "_13" .u16)), (4,"_16",.binary .lt (.move "_17" .u16) (.read "bald_elf_types::SHN_LORESERVE" .u16)),
  (5,"_20",.other "&(*_10)"), (5,"_19",.call ty [.move "_20" .other]),
  (6,"_18",.binary .ne (.move "_19" .u8) (.read "bald_elf_types::STT_GNU_IFUNC" .u8)),
  (7,"_24",.other "&(*(*_1).layout).sections.placements"), (7,"_26",.use (.copy "_6.file" .other)),
  (7,"_25",indexOf "File" "_26"), (8,"_23",.call indexing [.move "_24" .other,.move "_25" .usize]),
  (9,"_22",.other "&(*(*_23)) with_metadata(read (*_23).metadata)"), (9,"_28",.use (.copy "_13" .u16)),
  (9,"_27",.cast .usize (.move "_28" .u16)), (9,"_21",.call "core::slice::{[T]}::get" [.move "_22" .other,.move "_27" .usize]),
  (11,"_29",.use (.copy "(_21 as variant core::option::Option::Some)._0" .other)),
  (11,"_33",.use (.copy "(*_29).out_sec" .other)),
  (11,"_32",.call "bald_layout_placement::{bald_layout_placement::PlacementTarget}::output_section" [.move "_33" .other]),
  (12,"_31",.other "&_32"), (12,"_30",.call (option ++ "is_some") [.move "_31" .other]),
  (29,"_60",.use (.copy "_55" .u64)), (29,"_59",resolved "_60"), assignment 30 "_59",
  (37,"_92",.other "&(*_10)"), (37,"_91",.call ty [.move "_92" .other]),
  (38,"_90",.binary .eq (.move "_91" .u8) (.read "bald_elf_types::STT_TLS" .u8)),
  (39,"_95",.other "&(*(*_1).prep)"), (39,"_96",.other "&(*_10)"), (39,"_97",.use (.copy "_55" .u64)),
  (39,"_98",.other "&(*(*(*_7)).name) with_metadata(read (*(*_7)).name.metadata)"),
  (39,"_94",.call (preparation ++ "tls_offset") [.move "_95" .other,.move "_96" .other,.move "_97" .u64,.move "_98" .other]),
  (40,"_93",.call branch [.move "_94" .other]), (42,"_101",continued "_93"), (42,"_89",.use (.copy "_101" .u64))]

def fallback (t : Table) := writes t [
  (70,"_115",.other "&(*_1)"), (70,"_116",.use (.copy "_2" .usize)),
  (70,"_118",.other "&mut (*_4)"), (70,"_119",.other "&mut (*_5)"),
  (70,"_114",.call (resolver ++ "resolve_general") [.move "_115" .other,.move "_116" .usize,.move "_117" .other]),
  (71,"_113",.call branch [.move "_114" .other]),
  (73,"_122",.use (.copy "(_113 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)),
  (73,"_112",.use (.copy "_122" .other)),
  (73,"_111",.call (resolver ++ "resolve_fast::compact") [.move "_112" .other]),
  (76,"_120",.use (.move "(_113 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)),
  (76,"_121",.use (.move "_120" .other)),
  (76,"_0",.call ("core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> " ++
    "for core::result::Result<T, F>}::from_residual") [.move "_121" .other])] &&
  captures t 70 "_117" "()<&" [.move "_118" .other,.move "_119" .other] &&
  match at? t 74 "_0" with
  | some (.construct name (some 0) [.move "_111" .other]) =>
    starts name "core::result::Result<core::option::Option<bald_layout_assign_values::FastGlobalOut<"
  | _ => false

def compact (t : Table) := writes t [
  (0,"_4",.use (.copy "_1" .other)),
  (0,"_3",.call "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch" [.move "_4" .other]),
  (2,"_7",.use (.copy "(_3 as variant core::ops::control_flow::ControlFlow::Continue)._0" .other)),
  (2,"_2",.use (.copy "_7" .other)), (2,"_9",.use (.copy "_2.symbol" .other)),
  (2,"_10",.other "&(*_2.name) with_metadata(read _2.name.metadata)"),
  (3,"_5",.use (.copy "(_3 as variant core::ops::control_flow::ControlFlow::Break)._0" .other)),
  (3,"_6",.use (.copy "_5" .other)),
  (3,"_0",.call ("core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> " ++
    "for core::option::Option<T>}::from_residual") [.move "_6" .other])] &&
  captures t 2 "_8" "bald_layout_assign_values::FastGlobalOut<" [.move "_9" .other,.move "_10" .other] &&
  match at? t 2 "_0" with
  | some (.construct name (some 1) [.move "_8" .other]) =>
    starts name "core::option::Option<bald_layout_assign_values::FastGlobalOut<"
  | _ => false

def compactPath (p : Program) :=
  (List.range 6).map (fun i => p[i]?.join.map Block.exit) ==
    ([.jump 1, attempt "_3" 2 3, .jump 5, .jump 4, .jump 5, .ret] : List Exit).map some

def fast := guards data_fn_fast && fallback data_fn_fast && compact data_fn_compact && compactPath fn_compact

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
theorem forwarded : fast = true := by decide +kernel

#print axioms forwarded

end GlobalEffects.Inputs
