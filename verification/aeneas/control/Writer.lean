import Control_bald_output_dyn_meta
import DynWriterMir
import Decision
import Operands

/-! Version-section stores. Interpret the five actual ABI constructors using
the field values supplied by the iterator and successful offset conversions.
Check the source projections, arithmetic and normal paths separately. -/

open Aeneas.Control Aeneas.Control.Data Control_bald_output_dyn_meta
open Relr Relr.Dynamic.Writer Observe

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace VersionWriter

private def pod (bindings : List (String × Nat)) (args : Option (List Arg)) :
    Option (List Nat) := do
  let parts ← (← args).mapM fun arg => do
    let (ty, n) ← argValue bindings arg
    match ty with
    | .u16 => some (octets 2 n)
    | .u32 => some (octets 4 n)
    | _ => none
  return parts.flatten

private def record (pc : Nat) (dest name : String) :=
  fieldArgs data_fn_tables pc dest ("bald_elf_abi::" ++ name)

theorem records (v : VerNeed) (a : Aux) (d : VerDef) (name : Nat) (last : Bool) :
    pod [("_87", v.auxes.length), ("_97", v.file),
         ("_99", if last then 0 else 16 + v.auxes.length * 16)]
      (record 80 "_86" "Verneed") = some (Mir.need v last) ∧
    pod [("_149", a.hash), ("_150", a.flags), ("_151", a.index),
         ("_152", a.name), ("_154", if last then 0 else 16)]
      (record 97 "_148" "Vernaux") = some (Mir.aux a last) ∧
    pod [("_231", d.flags), ("_232", d.ndx), ("_233", Mir.count d), ("_234", d.hash),
         ("_235", if last then 0 else Mir.defSize d)]
      (record 186 "_230" "Verdef") = some (Mir.header d last) ∧
    pod [("_259", d.name), ("_261", if d.parents.isEmpty then 0 else 8)]
      (record 194 "_258" "Verdaux") = some (Mir.own d) ∧
    pod [("_292", name), ("_294", if last then 0 else 8)]
      (record 210 "_291" "Verdaux") = some (Mir.parent name last) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def add (p : String) (n : Nat) : Rhs := .binary (.add .panic) (.copy p .usize) (.int .usize n)
private def mul (p : String) (n : Nat) : Rhs := .binary (.mul .panic) (.copy p .usize) (.int .usize n)
private def eqLen (i n : String) : Rhs := .binary .eq (.move i .usize) (.move n .usize)
private def link (n : Nat) : Rhs := .use (.int .u32 n)
private def imageLen (p : String) : Rhs :=
  .call "bald_parallel_write::image::{bald_parallel_write::image::ImageMut<'a>}::len" [.move p .other]
private def start (len sections id need name : String) : Rhs :=
  .call "bald_output_dyn_meta::section_start"
    [.move len .usize,.move sections .other,.move id .other,.move need .usize,.move name .other]
private def get (p : String) : Rhs :=
  .call "bald_layout_types::{bald_layout_types::DynStringOffset}::get" [.move p .other]

theorem preflight :
    writes data_fn_tables [
      (2, "_7", .call "core::num::{usize}::checked_mul" [.move "_8" .usize, .int .usize 2]),
      (7, "_16", imageLen "_17"), (8, "_20", .use (.copy "_4" .usize)),
      (8, "_15", start "_16" "_18" "_19" "_20" "_21"),
      (52, "_59", imageLen "_60"), (53, "_63", .use (.copy "_46" .usize)),
      (53, "_58", start "_59" "_61" "_62" "_63" "_64"),
      (158, "_185", imageLen "_186"), (159, "_189", .use (.copy "_172" .usize)),
      (159, "_184", start "_185" "_187" "_188" "_189" "_190")] ∧
    writes data_fn_requirements [
      (7, "_19", .call "core::num::{usize}::checked_mul" [.move "_20" .usize, .int .usize 16]),
      (18, "_35", .call "core::num::{usize}::checked_add" [.move "_36" .usize, .move "_37" .usize])] ∧
    writes data_fn_record [
      (0, "_0", .call "core::num::{usize}::checked_add" [.move "_4" .usize, .int .usize 16])] ∧
    writes data_fn_definitions [
      (1, "_11", mul "_9" 8),
      (1, "_12", .binary (.add .panic) (.int .usize 28) (.copy "_8" .usize)),
      (1, "_5", .call "core::num::{usize}::checked_add" [.move "_6" .usize, .move "_7" .usize])] ∧
    writes data_fn_section [
      (6, "_22", .use (.copy "(*_6).size" .u64)),
      (11, "_28", .binary .gt (.move "_29" .usize) (.move "_30" .usize)),
      (20, "_53", .use (.copy "(*_6).offset" .other)),
      (25, "_62", .call "core::num::{usize}::checked_add" [.move "_63" .usize, .move "_64" .usize]),
      (30, "_72", .use (.copy "_1" .usize)), (30, "_70", .binary .gt (.move "_71" .usize) (.move "_72" .usize))] := by
  decide +kernel

theorem requirements : writes data_fn_tables [
    (19, "_42", mul "_41" 2), (19, "_43", .binary (.add .panic) (.copy "_39" .usize) (.copy "_40" .usize)),
    (19, "_36", .call "bald_binary_read::endian::ByteOrder::put_at"
      [.move "_37" .other, .move "_38" .usize, .move "_44" .u16]),
    (64, "_83", add "_82" 1), (65, "_80", eqLen "_81" "_84"),
    (70, "_98", .use (.copy "(*_79).soname_off" .other)), (70, "_97", get "_98"),
    (72, "_99", link 0), (74, "_108", mul "_106" 16),
    (74, "_109", .binary (.add .panic) (.int .usize 16) (.copy "_105" .usize)),
    (81, "_122", add "_121" 16), (84, "_129", add "_128" 16),
    (92, "_145", add "_144" 1), (93, "_142", eqLen "_143" "_146"),
    (93, "_149", .use (.copy "(*_141).hash" .u32)),
    (93, "_150", .use (.copy "(*_141).flags" .u16)),
    (93, "_151", .use (.copy "(*_141).index" .u16)),
    (93, "_153", .use (.copy "(*_141).name" .other)), (93, "_152", get "_153"),
    (95, "_154", link 0), (96, "_154", link 16),
    (97, "_164", add "_163" 16), (100, "_169", add "_127" 16)] := by
  decide +kernel

theorem definitions : writes data_fn_tables [
    (170, "_209", add "_208" 1), (171, "_206", eqLen "_207" "_210"),
    (172, "_219", add "_217" 1), (178, "_228", mul "_226" 8),
    (178, "_229", .binary (.add .panic) (.int .usize 20) (.copy "_225" .usize)),
    (178, "_231", .use (.copy "(*_205).flags" .u16)),
    (178, "_232", .use (.copy "(*_205).ndx" .u16)),
    (178, "_233", .use (.copy "_212" .u16)),
    (178, "_234", .use (.copy "(*_205).hash" .u32)), (179, "_235", link 0),
    (180, "_240", .use (.copy "_224" .usize)), (186, "_253", add "_252" 20),
    (189, "_260", .use (.copy "(*_205).name_off" .other)), (189, "_259", get "_260"),
    (192, "_261", link 0), (193, "_261", link 8),
    (194, "_271", add "_270" 20), (194, "_274", add "_273" 28),
    (204, "_323", .binary (.add .panic) (.copy "_195" .usize) (.copy "_322" .usize)),
    (205, "_293", .use (.copy "(*_290)" .other)), (205, "_292", get "_293"),
    (206, "_298", add "_297" 1), (207, "_295", eqLen "_296" "_299"),
    (208, "_294", link 0), (209, "_294", link 8),
    (210, "_304", add "_303" 28), (210, "_307", mul "_306" 8),
    (210, "_308", .binary (.add .panic) (.copy "_302" .usize) (.copy "_305" .usize)),
    (210, "_317", add "_316" 8)] := by
  decide +kernel

end VersionWriter

def main : IO Unit := do
  require fn_tables [(8, "::section_start"), (48, "::try_fold"), (53, "::section_start"),
    (154, "::try_fold"), (159, "::section_start")]
  for pc in [82,98,187,195,211] do
    require fn_tables [(pc, "::bytes_of"), (pc+1, "::copy_from_slice")]
  require fn_requirements [(1, "::try_from"), (8, "::and_then"), (13, "::try_from")]
  decisions "section bounds" fn_section 2 (fun b =>
    [(11, bit (b 0)), (23, "Continue"), (28, "Continue"), (30, bit (b 1))])
    (fun b => if b 0 then "short" else if b 1 then "outside" else "ok")
    [(18, "::Err", "short"), (35, "::Err", "outside"), (37, "::Ok", "ok")]
    {entry := 11} [11,30]
  sequences "version need" fn_tables 2 (fun b =>
    [(69, residual (b 0)), (71, bit (b 1)), (77, "Continue")])
    (fun b => if b 0 then [] else [if b 1 then "zero" else "size", "copy"])
    [(72, "_99 = const", "zero"), (74, "::try_from", "size"), (83, "::copy_from_slice", "copy")]
    {entry := 64, stop := [89]} [69,71]
  sequences "version definition" fn_tables 3 (fun b =>
    [(175, residual (b 0)), (178, bit (b 1)), (183, "Continue"), (191, bit (b 2))])
    (fun b => if b 0 then [] else
      [if b 1 then "zero" else "size", "definition", if b 2 then "end" else "parent", "name"])
    [(179, "_235 = const", "zero"), (180, "::try_from", "size"),
     (188, "::copy_from_slice", "definition"), (192, "_261 = const", "end"),
     (193, "_261 = const", "parent"), (196, "::copy_from_slice", "name")]
    {entry := 170, stop := [202]} [175,178,191]
  for (entry, test, dest) in [(89,94,"_154"),(202,207,"_294")] do
    sequences dest fn_tables 2 (fun b =>
      [(entry+1, arm (b 0) "Some" "None"), (test, bit (b 1))])
      (fun b => if b 0 then [if b 1 then "end" else "next", "copy"] else [])
      [(test+1, dest ++ " = const", "end"), (test+2, dest ++ " = const", "next"),
       (test+5, "::copy_from_slice", "copy")]
      {entry, stop := [61,166], iteration := true} [entry+1,test]
  IO.println "Checked five version record constructors, bounds, strides and links."
