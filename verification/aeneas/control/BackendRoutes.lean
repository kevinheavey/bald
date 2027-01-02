import Decision
import Operands
import DynBackendMir
import Control_bald_elf_types
import Control_bald_reloc
import Control_bald_output_dyn_relocs

/-! Bind the site predicates to their callers. A bit stands for a lookup,
flag test or predicate result. Repeated reads share a bit. The arch and
flavor cases use the same predicates as the functional proofs. -/
open Observe Aeneas.Control.Data Relr.Dynamic Relr.Dynamic.Backend
open Control_bald_elf_types Control_bald_reloc
open Control_bald_output_dyn_relocs

namespace BackendRoutes
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def packing (t : Table) := writes t [
  (0,"_8",.use (.copy "_4.1" .u64)), (0,"_9",.use (.copy "_5.0" .u64)),
  (0,"_10",.use (.copy "_5.1" .u64)), (7,"_21",.use (.copy "_10" .u64)),
  (10,"_22",.use (.copy "_6" .bool)), (13,"_28",.use (.copy "_8" .u64)),
  (13,"_30",.use (.copy "_9" .u64)), (13,"_31",.use (.copy "_10" .u64)),
  (13,"_29",.binary .or (.move "_30" .u64) (.move "_31" .u64)),
  (13,"_26",.call "bald_reloc::relr_input_packable"
    [.move "_27" .other,.move "_28" .u64,.move "_29" .u64])]

def wide (t : Table) := writes t [
  (194,"_296",.other "&two-phase-mut _14.symbolic"),
  (194,"_298",.use (.copy "_156" .u64)),
  (194,"_300",.use (.copy "_190" .u64)),
  (194,"_299",.cast .i64 (.move "_300" .u64)),
  (194,"_297",.construct "()<u64, u32, u32, i64>" none [
    .move "_298" .u64, .read "core::num::{u32}::MAX" .u32,
    .read "bald_elf_types::R_X86_64_RELATIVE64" .u32, .move "_299" .i64]),
  (194,"_26",.call "alloc::vec::{alloc::vec::Vec<T>}::push" [.move "_296" .other,.move "_297" .other])]

theorem wideRecord :
    writes data_fn_routeX32 [(0,"_1",.construct "bald_elf_types::Arch" (some 22) [])] &&
    writes data_fn_route [
      (2,"_16",.other "&_1"),
      (2,"_32",.use (.read "bald_reloc::relative_record::{promoted_const}<'13>" .other)),
      (2,"_17",.other "&(*_32)"),
      (2,"_15",.call "bald_elf_types::{impl core::cmp::PartialEq<bald_elf_types::Arch> for bald_elf_types::Arch}::eq"
        [.move "_16" .other,.move "_17" .other])] &&
    writes data_fn_wideRelative [(0,"_0",.use (.int .u32 38))] && wide data_fn_pie := by
  decide +kernel

theorem inputs :
    packing data_fn_route &&
    writes data_fn_inputAlignment [
      (0,"_3",.use (.copy "(*_1).script_input_policy" .other)),
      (0,"_5",.use (.copy "_3" .other)),
      (0,"_4",.call "bald_output_section_bits::{bald_output_section_bits::ScriptInputPolicy}::late_subalign"
        [.move "_5" .other]),
      (2,"_0",.use (.int .u64 1)),
      (3,"_7",.use (.copy "_3" .other)),
      (3,"_6",.call "bald_output_section_bits::{bald_output_section_bits::ScriptInputPolicy}::subalign"
        [.move "_7" .other]),
      (4,"_8",.use (.copy "_2" .u64)),
      (4,"_0",.call "core::option::{core::option::Option<T>}::unwrap_or"
        [.move "_6" .other,.move "_8" .u64])] &&
    writes data_fn_inputPackable [
      (0,"_4",.call "bald_reloc::relr_input_alignment" [.move "_5" .other,.move "_6" .u64]),
      (1,"_0",.call "bald_reloc::relr_packable" [.move "_4" .u64,.move "_7" .u64])] := by
  decide +kernel

def eligible (a : Wire.Arch) : IO Unit := do
  let u := bit (Mir.is_arm a)
  let v := bit (Mir.is_aarch64 a)
  let w := bit (Mir.is_riscv a)
  let x := bit (Mir.is_ppc64 a)
  let x86 := bit (a == .X86 || a == .X86_64)
  let extra := match a with
    | .Sparc64 => "Sparc64" | .Ppc32 => "Ppc32" | _ => "*"
  check "other PIE targets" fn_pie [[extra != "*"]]
    [(262,"const true",true),(263,"const false",false)] []
    {entry := 261, stop := [264], choices := [[(261,extra)]]}
  decisions "PIE site" fn_pie 5
    (fun b => [(97,bit (b 0)),(222,bit (b 1)),(231,arm (b 2) "Some" "*"),(239,bit (b 3)),
      (247,u),(250,v),(253,w),(256,x),(259,x86),(261,extra),(264,bit (extra != "*")),(266,arm (b 4) "Some" "*")])
    (fun b => Mir.piePath (b 0) (b 1) (b 2) (b 3) (Mir.eligible a) (b 4))
    [(98,".sym",.base),(223,"::sym",.localTLS),(232,"::Some",.symbolic),
     (240,"::sym",.tp),(267,"::Some",.irel),(16,"::next",.skip)]
    {entry := 97, stop := [98,223,232,240,267,16]}
    ([97,222,231,239] ++ if Mir.eligible a then [266] else [])

def select : IO Unit := do
  require fn_route [(0,"::typed_relative_site"),(2,"::eq"),(4,"::Wide"),
    (7,"::unaligned_dynamic_word"),(11,"::relr_word_site")]
  -- The x32 branch refines typed records, leaving all other decisions unchanged.
  decisions "relative representation" fn_route 6
    (fun b => [(1,bit (b 0)),(3,bit (b 1)),(8,bit (b 2)),(10,bit (b 3)),(12,bit (b 4)),(14,bit (b 5))])
    (fun b => (b 0 && b 1, Mir.route (b 0) (b 2) (b 3) (b 4) (b 5)))
    [(4,"::Wide",(true,.typed)),(5,"::Typed",(false,.typed)),(9,"::Unaligned",(false,.unaligned)),
     (15,"::Packed",(false,.packed)),(18,"::Ordinary",(false,.ordinary))] {} [1,3,8,10,12,14]
  -- The input's own alignment says nothing if only layout knows the SUBALIGN.
  decisions "input alignment" fn_inputAlignment 1 (fun b => [(1,bit (b 0))]) (fun b => b 0)
    [(2,"const 1",true),(3,"::subalign",false)] {} [1]
  let outputs := [(191,"::rtype",false),(194,"R_X86_64_RELATIVE64",true)]
  for isWide in [false,true] do
    rejectExchange fn_pie 190 "Wide" "Typed" [[isWide]] outputs
      {entry := 190, stop := [191,194], choices := [[(190,arm isWide "Wide" "Typed")]]}
  rejectChanges data_fn_pie wide [(194,"_298",.use (.copy "_190" .u64))]
  rejectChanges data_fn_route packing [
    (13,"_29",.binary .and (.move "_30" .u64) (.move "_31" .u64)),
    (13,"_28",.use (.copy "_9" .u64))]
  require fn_pie [(96,"::base_relative_site"),(221,"::module_tls_word"),(230,"::symbolic_word_gidx"),
    (238,"::tp_word"),(258,"::is_x86_family"),(265,"::irelative_site")]
  for a in Wire.all do
    eligible a
  decisions "fixed executable" fn_fixed 7
    (fun b => [(33,bit (b 0)),(34,bit (b 1)),(36,bit (b 2)),(38,bit (b 3)),
      (40,arm (b 4) "Some" "*"),(116,arm (b 5) "Some" "*"),(119,bit (b 6))])
    (fun b => Mir.fixedPath (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6))
    [(41,"::Some",.irel),(121,"::from_usize_unchecked",.symbolic),(13,"::next",.skip)]
    {entry := 33, stop := [41,121,13]} [33,34,36,38,40,116,119]

end BackendRoutes

def main : IO Unit := do
  BackendRoutes.select
  IO.println "Checked the choice of a record for a word and all 21 targets."
