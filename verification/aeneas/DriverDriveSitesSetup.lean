import DriverDriveSitesLocal

/-! Two internal call sites feeding the specialized paths. For GNU -s
with no GC, no version script and no emit_relocs, defer_debug is
!false (bb5,6). Thus the short circuit at bb16 passes false to
set_overlap_debug even if compression compared unequal. This checks
the setter; storage coherence through expansion is still external.
prepopulate_full_link preserves the outcome through Result::inspect
(including possible stats output), under the normal-return convention. -/
namespace LinkReference.Equivalence.DriverDriveSites
open Aeneas.Control Control_bald_elf_driver

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Data

private def moves (ns : List Nat) : List Arg := ns.map fun n => .move ("_" ++ toString n) .other
private def mv (n : Nat) : Rhs := .use (.move ("_" ++ toString n) .other)

private def check (p : Program) (t : Table) (i : Nat) (e : Exit) (row : List Write) : Bool :=
  decide ((p[i]?.join.map Block.exit) = some e) && decide (t.row? i = some row)
def configureRows (p : Program) (t : Table) : Bool :=
  check p t 0 (.switch (.value "move _5") [("true", 2), ("false", 1)] none) [⟨"_5", .use (.copy "(*(*_2).common).strip_debug" .bool)⟩] &&
  check p t 1 (.switch (.value "move _6") [("true", 2), ("false", 7)] none) [⟨"_6", .use (.copy "(*(*_2).common).strip_all" .bool)⟩] &&
  check p t 2 (.switch (.value "move _8") [("true", 3), ("false", 5)] none) [⟨"_8", .use (.copy "(*(*_2).elf).linking.ld_lld" .bool)⟩] &&
  check p t 5 (.jump 6) [⟨"_7", .use (.bool false)⟩] &&
  check p t 6 (.jump 8) [⟨"_4", .not (.move "_7" .bool)⟩] &&
  check p t 8 (.jump 9) [⟨"_13", .other "&(*_1)"⟩,
      ⟨"_12", .call "bald_input_load::{bald_input_load::InputContext<'a>}::storage" (moves [13])⟩] &&
  check p t 9 (.jump 10) [⟨"_11", .other "&(*_12)"⟩,
      ⟨"_14", .use (.copy "(*(*_2).elf).layout.gc_sections" .bool)⟩,
      ⟨"_15", .use (.copy "_4" .bool)⟩,
      ⟨"_10", .call "bald_input_storage::{bald_input_storage::LinkStorage}::set_section_policy" [(.move "_11" .other), (.move "_14" .bool), (.move "_15" .bool)]⟩] &&
  check p t 10 (.switch (.value "move _17") [("true", 11), ("false", 12)] none) [⟨"_17", .use (.copy "(*(*_2).elf).optimization.emit_relocs" .bool)⟩] &&
  check p t 12 (.jump 13) [⟨"_18", .other "&(*(*_2).elf).layout.compress_debug"⟩,
      ⟨"_20", .call "bald_args_elf::{impl core::default::Default for bald_args_elf::DebugCompress}::default" []⟩] &&
  check p t 13 (.jump 14) [⟨"_19", .other "&_20"⟩,
      ⟨"_16", .call "core::cmp::PartialEq::ne" (moves [18,19])⟩] &&
  check p t 14 (.jump 15) [] &&
  check p t 15 (.jump 16) [⟨"_24", .other "&(*_1)"⟩,
      ⟨"_23", .call "bald_input_load::{bald_input_load::InputContext<'a>}::storage" (moves [24])⟩] &&
  check p t 16 (.switch (.value "move _26") [("true", 20), ("false", 17)] none) [⟨"_22", .other "&(*_23)"⟩,
      ⟨"_26", .use (.copy "_4" .bool)⟩] &&
  check p t 20 (.jump 22) [⟨"_25", .use (.bool false)⟩] &&
  check p t 22 (.jump 23) [⟨"_21", .call "bald_input_storage::{bald_input_storage::LinkStorage}::set_overlap_debug" [(.move "_22" .other), (.move "_25" .bool)]⟩] &&
  check p t 23 (.switch (.value "move _29") [("true", 24), ("false", 28)] none) [⟨"_29", .use (.copy "(*(*_2).elf).layout.gc_sections" .bool)⟩] &&
  check p t 28 (.jump 29) [⟨"_34", .other "&(*(*_2).elf).dynamic.version_script"⟩,
      ⟨"_33", .call "core::option::{core::option::Option<T>}::as_ref" (moves [34])⟩] &&
  check p t 29 (.jump 30) [⟨"_35", .construct "bald_elf_driver::configure_parse::{closure}<'202, '203, '204, '205, '206, '207>" none []⟩,
      ⟨"_32", .call "core::option::{core::option::Option<T>}::filter" (moves [33,35])⟩] &&
  check p t 30 (.switch (.variant "_32") [("core::option::Option::Some", 31)] (some 47)) [] &&
  check p t 47 (.jump 48) [] &&
  check p t 48 (.switch (.value "move _49") [("true", 49), ("false", 62)] none) [⟨"_49", .use (.copy "(*(*_2).elf).linking.ld_lld" .bool)⟩]

theorem configureOperands : configureRows fn_configure data_fn_configure = true := by decide +kernel
#print axioms configureOperands

def preRows (p : Program) (t : Table) : Bool :=
  check p t 6 (.jump 7) [⟨"_20", .other "&(*(*_2).common).inputs"⟩,
      ⟨"_19", .other "&(*_20)"⟩,
      ⟨"_18", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" (moves [19])⟩] &&
  check p t 7 (.jump 8) [⟨"_17", .other "&(*_18) with_metadata(read _18.metadata)"⟩,
      ⟨"_21", .use (.copy "_4.primed_sizes" .other)⟩,
      ⟨"_25", .other "&_7"⟩,
      ⟨"_24", .other "&(*_25)"⟩,
      ⟨"_23", .call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" (moves [24])⟩] &&
  check p t 8 (.jump 9) [⟨"_22", .other "&(*_23) with_metadata(read _23.metadata)"⟩,
      ⟨"_26", .use (.copy "_5.bytes" .other)⟩,
      ⟨"_27", .other "&(*_3)"⟩,
      ⟨"_31", .other "&(*(*_2).common).output"⟩,
      ⟨"_30", .other "&(*_31)"⟩,
      ⟨"_29", .call "std::path::{impl core::ops::deref::Deref<std::path::Path> for std::path::PathBuf}::deref" (moves [30])⟩] &&
  check p t 9 (.jump 10) [⟨"_28", .other "&(*_29) with_metadata(read _29.metadata)"⟩,
      ⟨"_33", .use (.copy "(*(*_2).elf).output_kind" .other)⟩,
      ⟨"_32", .call "bald_args_elf::{bald_args_elf::OutputKind}::is_relocatable" (moves [33])⟩] &&
  check p t 10 (.switch (.value "move _37") [("true", 12), ("false", 11)] none) [⟨"_34", .use (.copy "(*(*_2).elf).layout.gc_sections" .bool)⟩,
      ⟨"_35", .use (.copy "_6" .usize)⟩,
      ⟨"_37", .use (.copy "(*(*_2).common).strip_debug" .bool)⟩] &&
  check p t 11 (.switch (.value "move _38") [("true", 12), ("false", 13)] none) [⟨"_38", .use (.copy "(*(*_2).common).strip_all" .bool)⟩] &&
  check p t 12 (.jump 16) [⟨"_36", .use (.bool true)⟩] &&
  check p t 16 (.switch (.value "move _43") [("true", 21), ("false", 17)] none) [⟨"_43", .use (.copy "(*(*_2).elf).layout.gc_sections" .bool)⟩] &&
  check p t 17 (.jump 18) [⟨"_45", .other "&(*(*_2).common).icf"⟩,
      ⟨"_52", .use (.read "bald_elf_driver::prepopulate_full_link::{promoted_const}<'288, '289, '290, '291, '292, '293, '294>" .other)⟩,
      ⟨"_46", .other "&(*_52)"⟩,
      ⟨"_44", .call "bald_args_common::{impl core::cmp::PartialEq<bald_args_common::IcfArg> for bald_args_common::IcfArg}::eq"
        (moves [45,46])⟩] &&
  check p t 18 (.switch (.value "move _44") [("true", 19), ("false", 20)] none) [] &&
  check p t 19 (.jump 22) [⟨"_47", .use (.copy "(*(*_2).elf).linking.incremental" .bool)⟩,
      ⟨"_42", .not (.move "_47" .bool)⟩] &&
  check p t 22 (.jump 23) [⟨"_48", .use (.copy "(*(*_2).elf).linking.incremental" .bool)⟩,
      ⟨"_16", .call "bald_elf_memory::start_layout_prepopulate" [(.move "_17" .other), (.move "_21" .other), (.move "_22" .other), (.move "_26" .other), (.move "_27" .other), (.move "_28" .other), (.move "_32" .bool), (.move "_34" .bool), (.move "_35" .usize), (.move "_36" .bool), (.move "_42" .bool), (.move "_48" .bool)]⟩] &&
  check p t 23 (.jump 24) [⟨"_50", .other "&(*(*_2).common)"⟩,
      ⟨"_51", .other "&(*_3)"⟩,
      ⟨"_49", .construct "bald_elf_driver::prepopulate_full_link::{closure}<'347, '348, '349, '350, '351, '352, '353, '354, '355, '356>" none
        (moves [50,51])⟩,
      ⟨"_0", .call "core::result::{core::result::Result<T, E>}::inspect" (moves [16,49])⟩] &&
  check p t 24 (.jump 25) [] &&
  check p t 25 .ret []

theorem preOperands : preRows fn_pre data_fn_pre = true := by decide +kernel
#print axioms preOperands


def configured (stripDebug : Bool) : Flow Nat :=
  lower fn_configure [(5,5),(6,6),(16,16),(20,20),(22,22)]
    [(0,flag stripDebug),(1,flag true),(2,flag false),(10,flag false),
     (16,flag (!false)),(23,flag false),(30,.other),(48,flag false)] 64 0

theorem overlapOff (stripDebug : Bool) : configured stripDebug =
    .emit 5 (.emit 6 (.emit 16 (.emit 20 (.emit 22 .ret)))) := by
  cases stripDebug <;> decide +kernel

/-- -s, GC off, ICF None. The two calls at 22 and 23 receive the
same transaction through _27 and the inspection closure capture. -/
def prep (stripDebug : Bool) : Flow Nat :=
  lower fn_pre [(22,22),(23,23)]
    [(10,flag stripDebug),(11,flag true),(16,flag false),(18,flag true)] 40 0

theorem prepFlow (d : Bool) : prep d = .emit 22 (.emit 23 .ret) := by
  cases d <;> decide +kernel

def setupRun {ε : Type} (d : Bool) (v : Except ε Unit) :=
  (prep d).execute (fun pc s => match pc with
    | 22 => some v
    | 23 => some s
    | _ => none) passed (.ok ())

theorem setupReturn {ε : Type} (d : Bool) (v : Except ε Unit) :
    setupRun d v = localRun start .warm () v := by
  rw [startReturn,setupRun,prepFlow]; rfl

#print axioms overlapOff
#print axioms setupReturn
end LinkReference.Equivalence.DriverDriveSites
