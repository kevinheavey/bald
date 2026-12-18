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
    pod [("_85", v.auxes.length), ("_95", v.file),
         ("_97", if last then 0 else 16 + v.auxes.length * 16)]
      (record 78 "_84" "Verneed") = some (Mir.need v last) ∧
    pod [("_147", a.hash), ("_148", a.flags), ("_149", a.index),
         ("_150", a.name), ("_152", if last then 0 else 16)]
      (record 95 "_146" "Vernaux") = some (Mir.aux a last) ∧
    pod [("_228", d.flags), ("_229", d.ndx), ("_230", Mir.count d), ("_231", d.hash),
         ("_232", if last then 0 else Mir.defSize d)]
      (record 183 "_227" "Verdef") = some (Mir.header d last) ∧
    pod [("_256", d.name), ("_258", if d.parents.isEmpty then 0 else 8)]
      (record 191 "_255" "Verdaux") = some (Mir.own d) ∧
    pod [("_289", name), ("_291", if last then 0 else 8)]
      (record 207 "_288" "Verdaux") = some (Mir.parent name last) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def add (p : String) (n : Nat) : Rhs := .binary (.add .panic) (.copy p .usize) (.int .usize n)
private def mul (p : String) (n : Nat) : Rhs := .binary (.mul .panic) (.copy p .usize) (.int .usize n)
private def eqLen (i n : String) : Rhs := .binary .eq (.move i .usize) (.move n .usize)
private def link (n : Nat) : Rhs := .use (.int .u32 n)
private def get (p : String) : Rhs :=
  .call "bald_layout_types::{bald_layout_types::DynStringOffset}::get" [.move p .other]

theorem preflight :
    writes data_fn_tables [
      (2, "_7", .call "core::num::{usize}::checked_mul" [.move "_8" .usize, .int .usize 2]),
      (7, "_19", .use (.copy "_4" .usize)), (51, "_61", .use (.copy "_45" .usize)),
      (156, "_186", .use (.copy "_170" .usize))] ∧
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
      (31, "_70", .binary .gt (.move "_71" .usize) (.move "_72" .usize))] := by
  decide +kernel

theorem requirements : writes data_fn_tables [
    (18, "_41", mul "_40" 2), (18, "_42", .binary (.add .panic) (.copy "_38" .usize) (.copy "_39" .usize)),
    (18, "_35", .call "bald_binary_read::endian::ByteOrder::put_at"
      [.move "_36" .other, .move "_37" .usize, .move "_43" .u16]),
    (62, "_81", add "_80" 1), (63, "_78", eqLen "_79" "_82"),
    (68, "_96", .use (.copy "(*_77).soname_off" .other)), (68, "_95", get "_96"),
    (70, "_97", link 0), (72, "_106", mul "_104" 16),
    (72, "_107", .binary (.add .panic) (.int .usize 16) (.copy "_103" .usize)),
    (79, "_120", add "_119" 16), (82, "_127", add "_126" 16),
    (90, "_143", add "_142" 1), (91, "_140", eqLen "_141" "_144"),
    (91, "_147", .use (.copy "(*_139).hash" .u32)),
    (91, "_148", .use (.copy "(*_139).flags" .u16)),
    (91, "_149", .use (.copy "(*_139).index" .u16)),
    (91, "_151", .use (.copy "(*_139).name" .other)), (91, "_150", get "_151"),
    (93, "_152", link 0), (94, "_152", link 16),
    (95, "_162", add "_161" 16), (98, "_167", add "_125" 16)] := by
  decide +kernel

theorem definitions : writes data_fn_tables [
    (167, "_206", add "_205" 1), (168, "_203", eqLen "_204" "_207"),
    (169, "_216", add "_214" 1), (175, "_225", mul "_223" 8),
    (175, "_226", .binary (.add .panic) (.int .usize 20) (.copy "_222" .usize)),
    (175, "_228", .use (.copy "(*_202).flags" .u16)),
    (175, "_229", .use (.copy "(*_202).ndx" .u16)),
    (175, "_230", .use (.copy "_209" .u16)),
    (175, "_231", .use (.copy "(*_202).hash" .u32)), (176, "_232", link 0),
    (177, "_237", .use (.copy "_221" .usize)), (183, "_250", add "_249" 20),
    (186, "_257", .use (.copy "(*_202).name_off" .other)), (186, "_256", get "_257"),
    (189, "_258", link 0), (190, "_258", link 8),
    (191, "_268", add "_267" 20), (191, "_271", add "_270" 28),
    (201, "_320", .binary (.add .panic) (.copy "_192" .usize) (.copy "_319" .usize)),
    (202, "_290", .use (.copy "(*_287)" .other)), (202, "_289", get "_290"),
    (203, "_295", add "_294" 1), (204, "_292", eqLen "_293" "_296"),
    (205, "_291", link 0), (206, "_291", link 8),
    (207, "_301", add "_300" 28), (207, "_304", mul "_303" 8),
    (207, "_305", .binary (.add .panic) (.copy "_299" .usize) (.copy "_302" .usize)),
    (207, "_314", add "_313" 8)] := by
  decide +kernel

end VersionWriter

def main : IO Unit := do
  require fn_tables [(7, "::section_start"), (47, "::try_fold"), (51, "::section_start"),
    (152, "::try_fold"), (156, "::section_start")]
  for pc in [80,96,184,192,208] do
    require fn_tables [(pc, "::bytes_of"), (pc+1, "::copy_from_slice")]
  require fn_requirements [(1, "::try_from"), (8, "::and_then"), (13, "::try_from")]
  decisions "section bounds" fn_section 2 (fun b =>
    [(11, bit (b 0)), (23, "Continue"), (28, "Continue"), (31, bit (b 1))])
    (fun b => if b 0 then "short" else if b 1 then "outside" else "ok")
    [(18, "::Err", "short"), (36, "::Err", "outside"), (38, "::Ok", "ok")]
    {entry := 11} [11,31]
  sequences "version need" fn_tables 2 (fun b =>
    [(67, residual (b 0)), (69, bit (b 1)), (75, "Continue")])
    (fun b => if b 0 then [] else [if b 1 then "zero" else "size", "copy"])
    [(70, "_97 = const", "zero"), (72, "::try_from", "size"), (81, "::copy_from_slice", "copy")]
    {entry := 62, stop := [87]} [67,69]
  sequences "version definition" fn_tables 3 (fun b =>
    [(172, residual (b 0)), (175, bit (b 1)), (180, "Continue"), (188, bit (b 2))])
    (fun b => if b 0 then [] else
      [if b 1 then "zero" else "size", "definition", if b 2 then "end" else "parent", "name"])
    [(176, "_232 = const", "zero"), (177, "::try_from", "size"),
     (185, "::copy_from_slice", "definition"), (189, "_258 = const", "end"),
     (190, "_258 = const", "parent"), (193, "::copy_from_slice", "name")]
    {entry := 167, stop := [199]} [172,175,188]
  for (entry, test, dest) in [(87,92,"_152"),(199,204,"_291")] do
    sequences dest fn_tables 2 (fun b =>
      [(entry+1, arm (b 0) "Some" "None"), (test, bit (b 1))])
      (fun b => if b 0 then [if b 1 then "end" else "next", "copy"] else [])
      [(test+1, dest ++ " = const", "end"), (test+2, dest ++ " = const", "next"),
       (test+5, "::copy_from_slice", "copy")]
      {entry, stop := [59,164], iteration := true} [entry+1,test]
  IO.println "Checked five version record constructors, bounds, strides and links."
